module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact

@[expose] public section

-- Preserve the set-valued simplex API of the original source.
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-! Graviterra · Reconstruction under independent composition · Michael J Reale, Ph.D. and ChatGPT Astra (AI) -/

/- From ShapeCells.lean -/
/-!
# Adjacent rays at a finite budget

By adding the endpoint vectors we obtain a new affordable ray or a
certificate that every interior word is too expensive.
-/

noncomputable section

namespace Replication.Shape

/-- Prices are positive and both singleton probes are available. -/
structure Budget where
  u : ℕ
  v : ℕ
  n : ℕ
  hu : 0 < u
  hv : 0 < v
  fu : u ≤ n
  fv : v ≤ n

/-- Adjacent rays at the given budget. -/
structure Cell (t : Budget) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  det : a * d = b * c + 1
  left : t.u * a + t.v * b ≤ t.n
  right : t.u * c + t.v * d ≤ t.n
  outside : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)

variable {t : Budget}

def Cell.Contains (s : Cell t) (x y : ℝ) : Prop :=
  s.b * x ≤ s.a * y ∧ s.c * y ≤ s.d * x

private theorem refine_cell {x y : ℝ} (k a b c d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (det : a * d = b * c + 1)
    (left : t.u * a + t.v * b ≤ t.n) (right : t.u * c + t.v * d ≤ t.n)
    (lo : b * x ≤ a * y) (hi : c * y ≤ d * x)
    (hk : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d) + k) :
    ∃ s : Cell t, s.Contains x y := by
  induction k generalizing a b c d with
  | zero => exact ⟨⟨a,b,c,d,ha,hd,det,left,right,by omega⟩, lo, hi⟩
  | succ k ih =>
    by_cases done : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)
    · exact ⟨⟨a,b,c,d,ha,hd,det,left,right,done⟩, lo, hi⟩
    have mid : t.u * (a+c) + t.v * (b+d) ≤ t.n := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rcases le_total (((b+d : ℕ) : ℝ) * x) (((a+c : ℕ) : ℝ) * y) with h|h
    · refine ih (a+c) (b+d) c d (by omega) hd ?_ mid right h hi ?_
      · rw [Nat.add_mul, Nat.add_mul, det, Nat.mul_comm d]
        omega
      · have hpos := Nat.mul_pos t.hv hd
        rw [Nat.mul_add, Nat.mul_add]
        omega
    · refine ih a b (a+c) (b+d) ha (by omega) ?_ left mid lo h ?_
      · rw [Nat.mul_add, Nat.mul_add, det, Nat.mul_comm a b]
        omega
      · have hpos := Nat.mul_pos t.hu ha
        rw [Nat.mul_add, Nat.mul_add]
        omega

/-- The cells cover every nonnegative real direction, including their boundaries. -/
theorem cover (t : Budget) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ s : Cell t, s.Contains x y := by
  apply refine_cell (x := x) (y := y) (t.n+1) 1 0 0 1 (by decide) (by decide)
    (by decide) (by simpa using t.fu) (by simpa using t.fv)
  · simpa using hy
  · simpa using hx
  · omega

/-- Every strict interior word costs at least the sum of the two endpoint costs. -/
theorem Cell.excludes (s : Cell t) (m n : ℕ) (hm : t.u * m + t.v * n ≤ t.n) :
    s.a * n ≤ s.b * m ∨ s.d * m ≤ s.c * n := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have mx : s.a + s.c ≤ m := by
    have h₃ := Nat.mul_le_mul_left s.a (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.c (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * m) s.det
    nlinarith only [h₃, h₄, h₅]
  have ny : s.b + s.d ≤ n := by
    have h₃ := Nat.mul_le_mul_left s.b (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.d (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * n) s.det
    nlinarith only [h₃, h₄, h₅]
  have h₆ := Nat.mul_le_mul_left t.u mx
  have h₇ := Nat.mul_le_mul_left t.v ny
  rw [Nat.mul_add] at h₆ h₇
  have := s.outside
  omega

#print axioms cover
#print axioms Cell.excludes
end Replication.Shape
end

/- From GraphBlocks.lean -/
/-!
# Integer solutions of the graph margin equations

Opposite losses form unimodular pairs. Each genuine two-way interaction
takes more than half of both row budgets. Eliminating this matching
leaves integer linear combinations, even when the original losses are fractional.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

/-- The loss on the first vertex is a/b and that on the second is c/d. -/
def Cell (l k : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < b ∧ 0 < d ∧ b*d = a*c+1 ∧ l*b = a ∧ k*d = c

theorem Cell.swap {l k : ℝ} (h : Cell l k) : Cell k l := by
  obtain ⟨a,b,c,d,hb,hd,he,hl,hk⟩ := h
  exact ⟨c,d,a,b,hd,hb,by rw [mul_comm, he, mul_comm a],hk,hl⟩

theorem Cell.nn {l k : ℝ} (h : Cell l k) : 0 ≤ l := by
  obtain ⟨a,b,c,d,hb,_,_,hl,_⟩ := h
  exact nonneg_of_mul_nonneg_left (by rw [hl]; positivity) (by exact_mod_cast hb)

theorem Cell.whole {l : ℝ} (h : Cell l 0) : ∃ n : ℕ, l = n := by
  obtain ⟨a,b,c,d,_,_,he,hl,hk⟩ := h
  have hc : c = 0 := by simpa using hk.symm
  have hb : b = 1 := (show b = 1 ∧ d = 1 by simpa [hc] using he).1
  exact ⟨a, by simpa [hb] using hl⟩

theorem Cell.half {l k : ℝ} (h : Cell l k) (hl : 0 < l) (hk : 0 < k) :
    1 ≤ 2*l*k := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  have hbd : 0 < (b:ℝ)*d := by positivity
  have ha : 0 < (a:ℝ) := by rw [← ea]; positivity
  have hc : 0 < (c:ℝ) := by rw [← ec]; positivity
  have hac : 1 ≤ (a:ℝ)*c := by
    have u : 0 < a := by exact_mod_cast ha
    have v : 0 < c := by exact_mod_cast hc
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos u v).ne'
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ hbd
  calc
    _ = (a:ℝ)*c+1 := by rw [one_mul, e]
    _ ≤ 2*(a:ℝ)*c := by linarith
    _ = _ := by rw [← ea, ← ec]; ring

/-- The first row of the inverse has natural number entries. -/
theorem Cell.inverse {l k : ℝ} (h : Cell l k) :
    ∃ p q : ℕ, 0 < p ∧ ∀ x y : ℝ, x = p*(x-l*y) + q*(y-k*x) := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  refine ⟨b*d,a*d,Nat.mul_pos hb hd,fun x y => ?_⟩
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  push_cast
  linear_combination -x*e + (d:ℝ)*y*ea + (a:ℝ)*x*ec

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {x : I → ℝ}

def step (L : I → I → ℝ) (x : I → ℝ) (i : I) := 1 + ∑ j, L i j * x j

def Mixed (L : I → I → ℝ) (i j : I) := 0 < L i j ∧ 0 < L j i

lemma step_mono (h : ∀ i j, Cell (L i j) (L j i)) : Monotone (step L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma fixed_below (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ step L y = y := by
  letI : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨step L z, fun i => add_nonneg zero_le_one
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (step_mono h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => step_mono h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

lemma mixed_large (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j : I} (hm : Mixed L i j) : x i < 2 * (L i j * x j) := by
  have hj := single_le_sum (s := univ) (f := fun k => L j k * x k)
    (fun k _ => mul_nonneg (h j k).nn (hx k)) (mem_univ i)
  have hj' : L j i * x i < x j := by linarith [show 1 + ∑ k, L j k * x k ≤ x j from hs j]
  have hhalf := (h i j).half hm.1 hm.2
  linarith [mul_le_mul_of_nonneg_right hhalf (hx i), mul_lt_mul_of_pos_left hj' hm.1]

/-- Two-way edges form a matching. -/
theorem matching (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j k : I} (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h i r).nn (hx r))
  rw [sum_pair bad] at z
  linarith [mixed_large h hx hs hj, mixed_large h hx hs hk,
    show 1 + ∑ r, L i r * x r ≤ x i from hs i]

omit [Fintype I] in
private lemma round_outside (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    {r : ℝ} (hr : r < 1) (hl : ∀ i, r * x i ≤ (⌊x i⌋₊:ℝ))
    (i : I) (s : Finset I) (hu : ∀ j ∈ s, ¬ Mixed L i j) :
    ∃ n : ℕ, r * (1 + ∑ j ∈ s, L i j * x j) < n ∧
      (n:ℝ) ≤ 1 + ∑ j ∈ s, L i j * x j := by
  have whole (j : I) (hj : j ∈ s) : ∃ m : ℕ, L i j = m := by
    rcases (h i j).nn.eq_or_lt with e|e
    · exact ⟨0, by simpa using e.symm⟩
    have z : L j i = 0 := le_antisymm (le_of_not_gt fun w => hu j hj ⟨e,w⟩) (h j i).nn
    exact Cell.whole (z ▸ h i j)
  choose! m hm using whole
  refine ⟨1 + ∑ j ∈ s, m j * ⌊x j⌋₊, ?_, ?_⟩
  · push_cast
    rw [mul_add, mul_one, mul_sum]
    apply add_lt_add_of_lt_of_le hr
    apply sum_le_sum
    intro j hj
    rw [hm j hj, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl j) (by positivity)
  · push_cast
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j hj
    rw [hm j hj]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (hx j)) (by positivity)

private lemma improve (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x = x) {r : ℝ} (hr : r < 1) (hl : ∀ i, r * x i ≤ (⌊x i⌋₊:ℝ))
    (i : I) : ∃ n : ℕ, r * x i < n ∧ (n:ℝ) ≤ x i := by
  classical
  have outer (u v : I) (hm : Mixed L u v) :
      ∃ n : ℕ, r * (x u - L u v * x v) < n ∧ (n:ℝ) ≤ x u - L u v * x v := by
    have z : x u - L u v * x v = 1 + ∑ j ∈ univ.erase v, L u j * x j := by
      have e := congrFun hs u
      unfold step at e
      rw [← add_sum_erase _ _ (mem_univ v)] at e
      linarith
    rw [z]
    exact round_outside h hx hr hl _ _ fun j hj hu =>
      (mem_erase.mp hj).1 (matching h hx hs.le hu hm)
  by_cases hm : ∃ j, Mixed L i j
  · obtain ⟨j,hj⟩ := hm
    obtain ⟨n,hn,bn⟩ := outer i j hj
    obtain ⟨m,hm,bm⟩ := outer j i ⟨hj.2,hj.1⟩
    obtain ⟨p,q,hp,eq⟩ := (h i j).inverse
    refine ⟨p*n+q*m, ?_, ?_⟩
    · push_cast
      calc
        _ = (p:ℝ)*(r*(x i-L i j*x j)) + (q:ℝ)*(r*(x j-L j i*x i)) := by
          linear_combination r * eq (x i) (x j)
        _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hn (by positivity))
          (mul_le_mul_of_nonneg_left hm.le (by positivity))
    · push_cast
      exact (add_le_add (mul_le_mul_of_nonneg_left bn (Nat.cast_nonneg p))
        (mul_le_mul_of_nonneg_left bm (Nat.cast_nonneg q))).trans_eq (eq _ _).symm
  · have H := round_outside h hx hr hl i univ fun j _ hj => hm ⟨j,hj⟩
    change ∃ n : ℕ, r * step L x i < n ∧ (n:ℝ) ≤ step L x i at H
    rwa [hs] at H

/-- Every feasible real upper bound contains an exact integer fixed point. -/
theorem integral (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ n : I → ℕ, (∀ i, (n i:ℝ) ≤ x i) ∧ step L (fun i => (n i:ℝ)) = fun i => (n i:ℝ) := by
  classical
  obtain ⟨y,hy,hyx,he⟩ := fixed_below h hx hs
  have hp (i : I) : 0 < y i := by
    have hi := congrFun he i
    rw [← hi]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => mul_nonneg (h i j).nn (hy j))
  refine ⟨fun i => ⌊y i⌋₊, fun i => (Nat.floor_le (hy i)).trans (hyx i), ?_⟩
  have eq : (fun i => (⌊y i⌋₊ : ℝ)) = y := by
    funext a
    apply le_antisymm (Nat.floor_le (hy a))
    by_contra! bad
    let f := fun i => (⌊y i⌋₊:ℝ) / y i
    obtain ⟨i,_,hi⟩ := exists_min_image univ f ⟨a,mem_univ _⟩
    have hr : f i < 1 := (hi a (mem_univ a)).trans_lt ((div_lt_one (hp a)).mpr bad)
    have hl (j) := (le_div_iff₀ (hp j)).mp (hi j (mem_univ j))
    obtain ⟨n,hn,bn⟩ := improve h hy he hr hl i
    have z : (n:ℝ) ≤ ⌊y i⌋₊ := by exact_mod_cast Nat.le_floor bn
    exact (hn.trans_le z).ne (div_mul_cancel₀ _ (hp i).ne')
  rw [eq, he]

#print axioms Cell.inverse
#print axioms matching
#print axioms integral
end Replication.GraphMargin
end

/- From GraphEdges.lean -/
/-!
# From short-word obstructions to finitely many pairs of losses

The two probes corresponding to an edge admit an open interval of winning
ratios. It lies in one of the cells of the two-probe budget. Enlarging
the interval to this cell preserves every prohibited word.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

def budget (q : ℕ) : Shape.Budget := ⟨1,1,q+1,one_pos,one_pos,Nat.le_add_left 1 q,Nat.le_add_left 1 q⟩

def Blocks (q : ℕ) (l k : ℝ) : Prop :=
  ∀ m n : ℕ, m+n ≤ q+1 → (m:ℝ) ≤ l*n ∨ (n:ℝ) ≤ k*m

/-- Ordered as (count on the second vertex, count on the first). -/
def Pattern (q : ℕ) (l k : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c

theorem Pattern.cell {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Cell l k := by
  obtain ⟨s,hl,hk⟩ := h
  exact ⟨s.b,s.a,s.c,s.d,s.ha,s.hd,s.det,hl,hk⟩

theorem Pattern.swap {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Pattern q k l := by
  obtain ⟨s,hl,hk⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl⟩

theorem Pattern.blocks {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Blocks q l k := by
  obtain ⟨s,hl,hk⟩ := h
  intro m n hm
  rcases s.excludes n m (by simpa [budget,add_comm] using hm) with e|e
  · left
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.a by exact_mod_cast s.ha)
    have z : (s.a:ℝ)*m ≤ (s.b:ℝ)*n := by exact_mod_cast e
    rw [← hl] at z
    linarith
  · right
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.d by exact_mod_cast s.hd)
    have z : (s.d:ℝ)*n ≤ (s.c:ℝ)*m := by exact_mod_cast e
    rw [← hk] at z
    linarith

theorem pure (q : ℕ) : Pattern q q 0 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,by simp,by simp⟩ <;>
    simp only [budget, one_mul] <;> omega

theorem refine_pair {q : ℕ} {l k x y : ℝ} (hb : Blocks q l k)
    (hx : 0 < x) (hy : 0 < y) (hl : l*y < x) (hk : k*x < y) :
    ∃ u v, Pattern q u v ∧ u ≤ l ∧ v ≤ k := by
  obtain ⟨s,h₁,h₂⟩ := Shape.cover (budget q) hy.le hx.le
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.ha
  have hd : (0:ℝ) < s.d := by exact_mod_cast s.hd
  refine ⟨(s.b:ℝ)/s.a,(s.c:ℝ)/s.d,
    ⟨s,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hd.ne'⟩, (div_le_iff₀ ha).mpr ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · rcases hb s.b s.a (by simpa [budget,add_comm] using s.left) with w|w
    · exact w
    · have pb : 0 < (s.b:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact ha.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hx.le, mul_lt_mul_of_pos_right hk pb]
  · rcases hb s.d s.c (by simpa [budget,add_comm] using s.right) with w|w
    · have pc : 0 < (s.c:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact hd.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hy.le, mul_lt_mul_of_pos_right hl pc]
    · exact w

variable {I : Type*} [Fintype I]

/-- q + 1 is the maximum prohibited length. Zero encodes a nonedge. -/
structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

def Form (G : Graph I) (L : I → I → ℝ) : Prop :=
  (∀ i, L i i = 0) ∧ ∀ i j, Pattern (G.q i j) (L i j) (L j i)

theorem refine_table (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hs : step U x ≤ x) (hx : 0 ≤ x)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ step L x ≤ x := by
  have strict (i j : I) : U i j * x j < x i := by
    have e := single_le_sum (s := univ) (f := fun r => U i r * x r)
      (fun r _ => mul_nonneg (hn i r) (hx r)) (mem_univ j)
    linarith [show 1 + ∑ r, U i r * x r ≤ x i from hs i]
  have hp (i : I) : 0 < x i := lt_of_le_of_lt (mul_nonneg (hn i i) (hx i)) (strict i i)
  have get (i j : I) :
      ∃ u v, Pattern (G.q i j) u v ∧ u ≤ U i j ∧ v ≤ U j i := by
    by_cases he : i = j
    · subst j
      exact ⟨0,0,by simpa [G.diag] using pure 0, hn i i,hn i i⟩
    exact refine_pair (hb i j he) (hp i) (hp j) (strict i j) (strict j i)
  choose u v hv using get
  let f := Fintype.equivFin I
  let L := fun i j => if f i < f j then u i j else if f j < f i then v j i else 0
  have diag (i) : L i i = 0 := by simp [L]
  have forward (i j : I) (e : f i < f j) : Pattern (G.q i j) (L i j) (L j i) := by
    simpa [L,e,not_lt.mpr e.le] using (hv i j).1
  refine ⟨L,⟨diag, ?_⟩, ?_⟩
  · intro i j
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact forward i j a
    · have z := f.injective a
      subst j
      simpa [G.diag,diag] using pure 0
    · rw [G.symm]
      exact (forward j i a).swap
  · intro i
    refine le_trans (add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (show L i j ≤ U i j from ?_) (hx j))) (hs i)
    unfold L
    split
    · exact (hv i j).2.1
    split
    · exact (hv j i).2.2
    · exact hn i j

#print axioms Pattern.blocks
#print axioms refine_pair
#print axioms refine_table
end Replication.GraphMargin
end

/- From GraphPrices.lean -/
/-!
# Splitting a two-way edge

Each mixed block dominates a weighted average of its two pure orientations.
The weights depend only on the cell, even for unequal vertex inputs.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem price_one {D p r l k x y Q : ℝ}
    (hl : 0 < l) (hk : 0 < k) (hy : 0 ≤ y) (hx : l*y ≤ x)
    (hD : 0 < D) (he : D - D*l*k = 1) (hp : p = D*l) (hp' : 1 ≤ p)
    (hQ : 0 ≤ Q) (hq : Q ≤ p+r) :
    y - k*x ≤ x ∧ p*Q*(y-k*x) ≤ (p+r)*l*y := by
  have b : D*(y-k*x) ≤ y := by
    have a := mul_le_mul_of_nonneg_left hx (mul_pos hD hk).le
    have z : (D-D*l*k)*y = 1*y := by rw [he]
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ hD
    calc
      _ ≤ y := b
      _ ≤ p*y := le_mul_of_one_le_left hy hp'
      _ = D*(l*y) := by rw [hp, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hD.le
  · calc
      _ = Q*l*(D*(y-k*x)) := by rw [hp]; ring
      _ ≤ Q*l*y := mul_le_mul_of_nonneg_left b (mul_nonneg hQ hl.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hl.le) hy

theorem prices {a : ℕ} {l k x y : ℝ} (h : Pattern a l k) (hl : 0 < l) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : l*y ≤ x) (h₂ : k*x ≤ y) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧
      (y-k*x ≤ x ∧ p*a*(y-k*x) ≤ (p+r)*l*y) ∧
      (x-l*y ≤ y ∧ r*a*(x-l*y) ≤ (r+p)*k*x) := by
  obtain ⟨s,el,ek⟩ := h
  have ha := s.ha
  have hd := s.hd
  have hb : 0 < s.b := by
    have w : 0 < (s.b:ℝ) := by rw [← el]; positivity
    exact_mod_cast w
  have hc : 0 < s.c := by
    have w : 0 < (s.c:ℝ) := by rw [← ek]; positivity
    exact_mod_cast w
  let D : ℝ := s.a*s.d
  let p : ℝ := s.b*s.d
  let r : ℝ := s.c*s.a
  have hp : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ s.b*s.d from Nat.mul_pos hb hd)
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ s.c*s.a from Nat.mul_pos hc ha)
  have ep : p = D*l := by unfold p D; rw [← el]; ring
  have er : r = D*k := by unfold r D; rw [← ek]; ring
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c + 1 := by exact_mod_cast s.det
  have he : D-D*l*k = 1 := by
    rw [← el, ← ek] at det
    unfold D
    linarith
  have q : a ≤ s.b*s.d + s.c*s.a := by
    have outside := s.outside
    simp only [budget, one_mul] at outside
    have bd : s.b + s.d ≤ s.b*s.d + 1 := by nlinarith
    have ca : s.c + s.a ≤ s.c*s.a + 1 := by nlinarith
    omega
  have hq : (a:ℝ) ≤ p+r := by unfold p r; exact_mod_cast q
  have hD : 0 < D := by unfold D; positivity
  refine ⟨p,r,zero_lt_one.trans_le hp,zero_lt_one.trans_le hr,?_,?_⟩
  · exact price_one hl hk hy h₁ hD he ep hp (Nat.cast_nonneg _) hq
  · exact price_one hk hl hx h₂ hD (by linarith) er hr (Nat.cast_nonneg _) (by linarith)

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

lemma row_strict (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (i j : I) : L i j * x j < x i := by
  have z := single_le_sum (s := univ) (f := fun r => L i r * x r)
    (fun r _ => mul_nonneg (h.2 i r).cell.nn (hx r)) (mem_univ j)
  linarith [show 1 + ∑ r, L i r * x r = x i from congrFun he i]

omit [Fintype I] in
lemma at_least_one (h : Form G L) {i j : I} (hl : 0 < L i j) (hn : ¬ Mixed L i j) :
    1 ≤ L i j := by
  have z : L j i = 0 := le_antisymm (le_of_not_gt fun w => hn ⟨hl,w⟩) (h.2 j i).cell.nn
  obtain ⟨n,e⟩ := Cell.whole (z ▸ (h.2 i j).cell)
  rw [e] at hl ⊢
  have hn : 0 < n := by exact_mod_cast hl
  exact_mod_cast (show 1 ≤ n from hn)

#print axioms prices
#print axioms row_strict
end Replication.GraphMargin
end

/- From GraphSupply.lean -/
/-!
# Graph equations with distinct positive supplies

The two possible replacements of a mixed edge can have different
positive inhomogeneous terms. A joint invariant bounds the weighted
average of both iterations and yields simultaneous fixed points.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I] {x d e : I → ℝ} {L A B : I → I → ℝ} {p q : ℝ}

def supply (d : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) (i : I) :=
  d i + ∑ j, L i j * x j

lemma supply_mono (d : I → ℝ) (h : ∀ i j, Cell (L i j) (L j i)) :
    Monotone (supply d L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma supply_below (h : ∀ i j, Cell (L i j) (L j i)) (hd : ∀ i, 0 < d i)
    (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ supply d L y = y := by
  letI : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨supply d L z, fun i => add_nonneg (hd i).le
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (supply_mono d h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => supply_mono d h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

/-- Obtain simultaneous fixed points without a separate spectral estimate. -/
theorem supply_fixed (hA : ∀ i j, Cell (A i j) (A j i))
    (hB : ∀ i j, Cell (B i j) (B j i)) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (P : (I → ℝ) → (I → ℝ) → Prop) (hc : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2})
    (h0 : P 0 0)
    (hstep : ∀ y z, 0 ≤ y → 0 ≤ z → P y z →
      (∀ i, p * y i + q * z i ≤ (p+q) * x i) →
      P (supply d A y) (supply e B z) ∧ ∀ i, p * supply d A y i + q * supply e B z i ≤ (p+q) * x i) :
    ∃ y z, 0 ≤ y ∧ 0 ≤ z ∧ supply d A y = y ∧ supply e B z = z ∧ P y z ∧
      ∀ i, p * y i + q * z i ≤ (p+q) * x i := by
  let F := fun w : (I → ℝ) × (I → ℝ) => (supply d A w.1, supply e B w.2)
  have hF : Continuous F := by
    unfold F supply
    fun_prop
  let S := {w : (I → ℝ) × (I → ℝ) | 0 ≤ w ∧ w ≤ F w ∧ P w.1 w.2 ∧
    p • w.1 + q • w.2 ≤ (p+q) • x}
  have hclosed : IsClosed S := by
    have hmix : Continuous (fun w : (I → ℝ) × (I → ℝ) => p • w.1 + q • w.2) := by fun_prop
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id hF).inter
        (hc.inter (isClosed_le hmix continuous_const)))
  have hcompact : IsCompact S := by
    let upper := ((fun i => (p+q) * x i / p), (fun i => (p+q) * x i / q))
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := 0) (b := upper)) hclosed
    rintro ⟨y,z⟩ ⟨hn,_,_,hb⟩
    have b (i : I) : p * y i + q * z i ≤ (p+q) * x i := hb i
    refine ⟨hn, ?_, ?_⟩
    · intro i
      exact (le_div_iff₀' hp).mpr ((le_add_of_nonneg_right
        (mul_nonneg hq.le (hn.2 i))).trans (b i))
    · intro i
      exact (le_div_iff₀' hq).mpr ((le_add_of_nonneg_left
        (mul_nonneg hp.le (hn.1 i))).trans (b i))
  have hem : S.Nonempty := by
    refine ⟨(0,0), le_rfl, ⟨?_,?_⟩, h0, ?_⟩
    · intro i
      change 0 ≤ supply d A 0 i
      simpa [supply] using (hd i).le
    · intro i
      change 0 ≤ supply e B 0 i
      simpa [supply] using (he i).le
    · intro i
      change p * 0 + q * 0 ≤ (p+q) * x i
      simpa using mul_nonneg (add_pos hp hq).le (hx i)
  let cost := fun w : (I → ℝ) × (I → ℝ) => (∑ i, w.1 i) + ∑ i, w.2 i
  have hcost : Continuous cost := by
    unfold cost
    fun_prop
  obtain ⟨⟨y,z⟩, ⟨hn,hm,hP,hb⟩, hmax⟩ := hcompact.exists_isMaxOn hem hcost.continuousOn
  obtain ⟨hP',hb'⟩ := hstep y z hn.1 hn.2 hP hb
  have hnext : (supply d A y,supply e B z) ∈ S :=
    ⟨hn.trans hm, ⟨supply_mono d hA hm.1, supply_mono e hB hm.2⟩, hP', hb'⟩
  have hle : (∑ i, supply d A y i) + ∑ i, supply e B z i ≤ (∑ i, y i) + ∑ i, z i := hmax hnext
  have hy (i : I) (_ : i ∈ univ) : y i ≤ supply d A y i := hm.1 i
  have hz (i : I) (_ : i ∈ univ) : z i ≤ supply e B z i := hm.2 i
  have ey := (sum_eq_sum_iff_of_le hy).mp (by linarith [sum_le_sum hy, sum_le_sum hz])
  have ez := (sum_eq_sum_iff_of_le hz).mp (by linarith [sum_le_sum hy, sum_le_sum hz])
  exact ⟨y,z,hn.1,hn.2,funext fun i => (ey i (mem_univ i)).symm,
    funext fun i => (ez i (mem_univ i)).symm,hP,hb⟩

/-- At least one of the two branches costs no more than the starting point. -/
theorem supply_bound (hA : ∀ i j, Cell (A i j) (A j i))
    (hB : ∀ i j, Cell (B i j) (B j i)) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (P : (I → ℝ) → (I → ℝ) → Prop) (hc : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2})
    (h0 : P 0 0)
    (hstep : ∀ y z, 0 ≤ y → 0 ≤ z → P y z →
      (∀ i, p * y i + q * z i ≤ (p+q) * x i) →
      P (supply d A y) (supply e B z) ∧ ∀ i, p * supply d A y i + q * supply e B z i ≤ (p+q) * x i) :
    (∃ y, 0 ≤ y ∧ supply d A y = y ∧ ∑ i, y i ≤ ∑ i, x i) ∨
    (∃ z, 0 ≤ z ∧ supply e B z = z ∧ ∑ i, z i ≤ ∑ i, x i) := by
  obtain ⟨y,z,hy,hz,ey,ez,_,hb⟩ := supply_fixed hA hB hd he hp hq hx P hc h0 hstep
  by_cases h : ∑ i, y i ≤ ∑ i, x i
  · exact Or.inl ⟨y,hy,ey,h⟩
  refine Or.inr ⟨z,hz,ez,?_⟩
  by_contra! h'
  have hs := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  linarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) hp, mul_lt_mul_of_pos_left h' hq]

#print axioms supply_below
#print axioms supply_fixed
#print axioms supply_bound
end Replication.GraphMargin
end

/- From GraphRation.lean -/
/-!
# Splitting a two-way edge with integer residual allowances

An integer strict win can have residual below one when the losses
are fractional. Retaining the cell denominators gives the smaller
residuals needed for a split into two integral orientations.
-/
noncomputable section
namespace Replication.GraphMargin

def Ration (q : ℕ) (l k u v : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c ∧ 1 ≤ u*s.a ∧ 1 ≤ v*s.d

theorem Ration.swap {q : ℕ} {l k u v : ℝ} (h : Ration q l k u v) :
    Ration q k l v u := by
  obtain ⟨s,hl,hk,hu,hv⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl,hv,hu⟩

theorem ration_pure (q : ℕ) : Ration q q 0 1 1 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,
    by simp,by simp,by simp,by simp⟩ <;> simp only [budget, one_mul] <;> omega

private theorem ration_one {a b c d l k x y u v p r Q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hdet : a*d = b*c+1)
    (hl : l*a = b) (hk : k*d = c) (hu : 1 ≤ u*a) (hv : 1 ≤ v*d)
    (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) (hp : p = b+d-1) (hr : 0 ≤ r)
    (hq : Q ≤ p+r) :
    1+y-v-k*x ≤ x ∧ p*Q*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y)) := by
  have inv : x = a*d*(x-l*y) + b*d*(y-k*x) := by
    linear_combination -x*hdet + (b*x)*hk + (d*y)*hl
  have hp' : 1 ≤ p := by linarith
  have hp0 := zero_le_one.trans hp'
  have had : 1 ≤ a*d := one_le_mul_of_one_le_of_one_le ha hd
  have hbd : p ≤ b*d := by
    linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  have ud := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd)
  have vb := mul_le_mul_of_nonneg_right hv (zero_le_one.trans hb)
  have ex := mul_le_mul_of_nonneg_right had (show 0 ≤ x-l*y-u by linarith)
  have ey := mul_le_mul_of_nonneg_right hbd (show 0 ≤ y-k*x-v by linarith)
  have lower : (1+x-u-l*y) + p*(1+y-v-k*x) ≤ x := by linarith
  have fy : 0 ≤ 1+y-v-k*x := by linarith
  constructor
  · linarith [le_mul_of_one_le_left fy hp']
  · calc
      _ = Q * (p*(1+y-v-k*x)) := by ring
      _ ≤ (p+r) * (p*(1+y-v-k*x)) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg hp0 fy)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hp0 hr)

theorem ration_prices {a : ℕ} {l k x y u v : ℝ} (h : Ration a l k u v)
    (hl : 0 < l) (hk : 0 < k) (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧
      (1+y-v-k*x ≤ x ∧ p*a*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y))) ∧
      (1+x-u-l*y ≤ y ∧ r*a*(1+x-u-l*y) ≤ (r+p)*(y-(1+y-v-k*x))) := by
  obtain ⟨s,el,ek,hu,hv⟩ := h
  have ha : 1 ≤ (s.a:ℝ) := by exact_mod_cast (show 1 ≤ s.a from s.ha)
  have hd : 1 ≤ (s.d:ℝ) := by exact_mod_cast (show 1 ≤ s.d from s.hd)
  have hb : 1 ≤ (s.b:ℝ) := by
    have pos : 0 < (s.b:ℝ) := by rw [← el]; exact mul_pos hl (zero_lt_one.trans_le ha)
    have hn : 0 < s.b := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.b from hn)
  have hc : 1 ≤ (s.c:ℝ) := by
    have pos : 0 < (s.c:ℝ) := by rw [← ek]; exact mul_pos hk (zero_lt_one.trans_le hd)
    have hn : 0 < s.c := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.c from hn)
  let p : ℝ := (s.b:ℝ)+s.d-1
  let r : ℝ := (s.c:ℝ)+s.a-1
  have hp : 0 < p := by unfold p; linarith
  have hr : 0 < r := by unfold r; linarith
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c+1 := by exact_mod_cast s.det
  have hq : (a:ℝ) ≤ p+r := by
    have out := s.outside
    simp only [budget, one_mul] at out
    have z : (a:ℝ)+2 ≤ s.a+(s.b:ℝ)+(s.c+(s.d:ℝ)) := by
      exact_mod_cast (show a+2 ≤ s.a+s.b+(s.c+s.d) by omega)
    unfold p r
    linarith
  refine ⟨p,r,hp,hr,?_,?_⟩
  · exact ration_one ha hb hd det el ek hu hv hx hy rfl hr.le hq
  · exact ration_one hd hc ha (by linarith) ek el hv hu hy hx rfl hp.le (by linarith)

#print axioms Ration.swap
#print axioms ration_pure
#print axioms ration_prices
end Replication.GraphMargin
end

/- From GraphSeed.lean -/
/-!
# Residual allowances in a strictly winning integer word

The losses in a row are integers except possibly for one two-way edge.
After clearing its denominator, the strict residual is a positive integer.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {G : Graph I} {L : I → I → ℝ}

/-- Strict positivity alone implies that two-way edges form a matching. -/
theorem strict_matching {x : I → ℝ} (h : Form G L) (hx : 0 ≤ x)
    (hw : ∀ i, (∑ j, L i j * x j) < x i) {i j k : I}
    (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  have large (u : I) (hu : Mixed L i u) : x i < 2 * (L i u * x u) := by
    have a : L u i * x i < x u :=
      (single_le_sum (f := fun v => L u v * x v)
        (fun v _ => mul_nonneg (h.2 u v).cell.nn (hx v)) (mem_univ i)).trans_lt (hw u)
    have b := (h.2 i u).cell.half hu.1 hu.2
    linarith [mul_le_mul_of_nonneg_right b (hx i),mul_lt_mul_of_pos_left a hu.1]
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h.2 i r).cell.nn (hx r))
  rw [sum_pair bad] at z
  linarith [large j hj,large k hk,hw i]

/-- Only the two-way entries need an explicit denominator certificate. -/
private theorem clear_row (h : Form G L) (n : I → ℕ) (i : I)
    (hi : (∑ j, L i j * (n j:ℝ)) < n i)
    {a : ℕ} (ha : 0 < a) (hd : ∀ j, Mixed L i j → ∃ b : ℕ, L i j * a = b) :
    1 ≤ ((n i:ℝ) - ∑ j, L i j * (n j:ℝ)) * a := by
  have den (j : I) : ∃ b : ℕ, L i j * a = b := by
    by_cases m : Mixed L i j
    · exact hd j m
    rcases (h.2 i j).cell.nn.eq_or_lt with e|e
    · exact ⟨0,by rw [← e,zero_mul,Nat.cast_zero]⟩
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun w => m ⟨e,w⟩) (h.2 j i).cell.nn
    obtain ⟨b,hb⟩ := Cell.whole (z ▸ (h.2 i j).cell)
    exact ⟨b*a,by rw [hb,Nat.cast_mul]⟩
  choose b hb using den
  have eq : (∑ j, L i j * (n j:ℝ)) * a = ((∑ j, b j * n j : ℕ) : ℝ) := by
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_right_comm,hb,Nat.cast_mul]
  have lt := mul_lt_mul_of_pos_right hi (show 0 < (a:ℝ) by exact_mod_cast ha)
  rw [eq] at lt
  have int : (∑ j, b j * n j) < n i * a := by exact_mod_cast lt
  have one : ((∑ j, b j * n j : ℕ) : ℝ) + 1 ≤ (n i:ℝ) * a := by
    exact_mod_cast Nat.succ_le_of_lt int
  rw [sub_mul,eq]
  linarith

/-- Exact residuals seed every mixed allowance and each isolated row. -/
theorem seed (n : I → ℕ) (h : Form G L)
    (hw : ∀ i, (∑ j, L i j * (n j:ℝ)) < n i) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
      (∀ i j, Mixed L i j → Ration (G.q i j) (L i j) (L j i) (d i) (d j)) ∧
      (∀ i, (∀ j, ¬ Mixed L i j) → 1 ≤ d i) ∧
      ∀ i, d i + ∑ j, L i j * (n j:ℝ) ≤ n i := by
  let d := fun i => (n i:ℝ) - ∑ j, L i j * (n j:ℝ)
  have same {i j k} (hj : Mixed L i j) (hk : Mixed L i k) : j = k :=
    strict_matching (x := fun i => (n i:ℝ)) h (fun _ => Nat.cast_nonneg _) hw hj hk
  refine ⟨d,fun i => sub_pos.mpr (hw i),?_,?_,fun i => (sub_add_cancel _ _).le⟩
  · intro i j m
    obtain ⟨s,hl,hk⟩ := h.2 i j
    refine ⟨s,hl,hk,clear_row h n i (hw i) s.ha ?_,clear_row h n j (hw j) s.hd ?_⟩
    · intro k mk
      rw [same mk m]
      exact ⟨s.b,hl⟩
    intro k mk
    rw [same mk (show Mixed L j i from ⟨m.2,m.1⟩)]
    exact ⟨s.c,hk⟩
  intro i no
  simpa [d] using clear_row h n i (hw i) (a := 1) one_pos (fun j hj => (no j hj).elim)

#print axioms strict_matching
#print axioms seed
end Replication.GraphMargin
end

/- From GraphSplit.lean -/
/-!
# Allowances for graph reduction

Unit row totals always suffice. Integer words also permit smaller
positive allowances at a two-way edge, controlled by its denominators.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x d : I → ℝ}

structure Ready (G : Graph I) (L : I → I → ℝ) (d : I → ℝ) : Prop where
  form : Form G L
  pos : ∀ i, 0 < d i
  mixed : ∀ i j, Mixed L i j → Ration (G.q i j) (L i j) (L j i) (d i) (d j)
  pure : ∀ i, (∀ j, ¬ Mixed L i j) → 1 ≤ d i

omit [Fintype I] in
lemma unit_ready (h : Form G L) : Ready G L (fun _ => 1) := by
  refine ⟨h,fun _ => one_pos,?_,fun _ _ => le_rfl⟩
  intro i j _
  obtain ⟨s,hl,hk⟩ := h.2 i j
  exact ⟨s,hl,hk,by rw [one_mul]; exact_mod_cast (show 1 ≤ s.a from s.ha),
    by rw [one_mul]; exact_mod_cast (show 1 ≤ s.d from s.hd)⟩

lemma Ready.row (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (i j : I) : d i + L i j*x j ≤ x i := by
  refine le_trans ?_ (congrFun he i).le
  exact add_le_add le_rfl (single_le_sum (f := fun r => L i r*x r)
    (fun r _ => mul_nonneg (h.form.2 i r).cell.nn (hx r)) (mem_univ j))

lemma Ready.pair (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    {i j k : I} (mj : Mixed L i j) (mk : Mixed L i k) : j = k := by
  apply strict_matching h.form hx _ mj mk
  intro u
  have en := congrFun he u
  unfold supply at en
  linarith [h.pos u]

variable [DecidableEq I]

def reset (d : I → ℝ) (i j u : I) : ℝ := if u = i ∨ u = j then 1 else d u

omit [Fintype I] in
lemma reset_pos (h : Ready G L d) (i j k : I) : 0 < reset d i j k := by
  unfold reset
  split
  · exact one_pos
  · exact h.pos k

#print axioms unit_ready
#print axioms Ready.pair
end Replication.GraphMargin
end

/- From GraphTurn.lean -/
/-!
# Replacing two-way edges by orientations

Split a mixed edge of minimum endpoint weight. Its external inputs
are all earlier than either endpoint. They stay bounded separately
in the two branches, while all later vertices need only an average bound.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
  {G : Graph I} {L : I → I → ℝ} {x d : I → ℝ} {i j : I}

/-- The new edge points from j to i. -/
def turn (L : I → I → ℝ) (i j : I) (q : ℕ) (u v : I) : ℝ :=
  if u = i ∧ v = j then q else if u = j ∧ v = i then 0 else L u v

omit [Fintype I] in
theorem turned (h : Form G L) (e : i ≠ j) : Form G (turn L i j (G.q i j)) := by
  constructor
  · intro u
    by_cases a : u = i
    · subst u; simp [turn,e,h.1]
    · simp [turn,a,h.1]
  intro u v
  by_cases a : u = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := a
    simpa [turn,e,e.symm] using pure (G.q u v)
  by_cases b : u = j ∧ v = i
  · obtain ⟨rfl,rfl⟩ := b
    rw [G.symm]
    simpa [turn,e,e.symm] using (pure (G.q v u)).swap
  have c : ¬ (v = i ∧ u = j) := fun g => b g.symm
  have d : ¬ (v = j ∧ u = i) := fun g => a g.symm
  simpa only [turn, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d] using h.2 u v

omit [Fintype I] in
theorem fewer {Q : ℕ} (e : i ≠ j) {u v : I}
    (h : Mixed (turn L i j Q) u v) : Mixed L u v ∧ u ≠ i ∨ Mixed L i v ∧ u = i ∧ v ≠ j := by
  by_cases a : u = i
  · subst u
    by_cases b : v = j
    · subst v
      simp [Mixed,turn,e,e.symm] at h
    · exact Or.inr ⟨by simpa [Mixed,turn,e,b] using h,rfl,b⟩
  · by_cases b : u = j ∧ v = i
    · obtain ⟨rfl,rfl⟩ := b
      simp [Mixed,turn,e,e.symm] at h
    · have c : ¬ (v = i ∧ u = j) := fun g => b g.symm
      exact Or.inl ⟨by simpa [Mixed,turn,a,b,c] using h,a⟩

lemma ready_turn (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) : Ready G (turn L i j (G.q i j)) (reset d i j) := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have avoid (u v) (m : Mixed (turn L i j (G.q i j)) u v) : u ≠ i ∧ u ≠ j := by
    rcases fewer e m with ⟨mu,ui⟩ | ⟨mu,_,vj⟩
    · refine ⟨ui,?_⟩
      intro t
      subst u
      have vv := h.pair hx he mu (show Mixed L j i from ⟨hm.2,hm.1⟩)
      subst v
      simp [Mixed, turn, e.symm] at m
    · exact (vj (h.pair hx he mu hm)).elim
  refine ⟨turned h.form e,reset_pos h i j,?_,?_⟩
  · intro u v m
    obtain ⟨ui,uj⟩ := avoid _ _ m
    obtain ⟨vi,vj⟩ := avoid v u ⟨m.2,m.1⟩
    simp [Mixed,turn,ui,uj,vi,vj] at m
    simpa [turn,reset,ui,uj,vi,vj] using h.mixed u v m
  · intro u no
    unfold reset
    split
    · exact le_rfl
    · rename_i ne
      push Not at ne
      apply h.pure
      intro v mv
      exact no v (by simpa [Mixed,turn,ne.1,ne.2] using mv)

def ext (L : I → I → ℝ) (x : I → ℝ) (i j : I) :=
  1 + ∑ k ∈ univ.erase j, L i k * x k

lemma ext_eq (he : supply d L x = x) (i j : I) :
    ext L x i j = 1 + x i - d i - L i j * x j := by
  have e := congrFun he i
  unfold supply at e
  rw [← add_sum_erase _ _ (mem_univ j)] at e
  unfold ext
  linarith

lemma ext_turn (e : i ≠ j) (Q : ℕ) (y : I → ℝ) :
    supply (reset d i j) (turn L i j Q) y i = ext L y i j + Q*y j ∧
    supply (reset d i j) (turn L i j Q) y j = ext L y j i := by
  constructor
  · unfold supply ext
    rw [← add_sum_erase _ _ (mem_univ j)]
    have z : (∑ k ∈ univ.erase j, turn L i j Q i k*y k) =
        ∑ k ∈ univ.erase j, L i k*y k := by
      exact sum_congr rfl fun k hk => by simp [turn,e,(mem_erase.mp hk).1]
    rw [z]
    simp [turn,reset]; ring
  · unfold supply ext
    rw [← add_sum_erase _ _ (mem_univ i)]
    have z : (∑ k ∈ univ.erase i, turn L i j Q j k*y k) =
        ∑ k ∈ univ.erase i, L j k*y k := by
      exact sum_congr rfl fun k hk => by simp [turn,e.symm,(mem_erase.mp hk).1]
    rw [z]
    simp [turn,e.symm,reset]

lemma untouched (u : I) (a : u ≠ i) (b : u ≠ j) (Q : ℕ) (y : I → ℝ) :
    supply (reset d i j) (turn L i j Q) y u = supply d L y u := by simp [supply,reset, turn,a,b]

lemma early_ext (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) (hij : ext L x i j ≤ x j)
    {t : ℝ} (ht : t = min (x i) (x j))
    {y : I → ℝ} (hy : ∀ k, x k < t → y k ≤ x k) :
    ext L y i j ≤ ext L x i j := by
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k hk
  rcases (h.form.2 i k).cell.nn.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_mul]
  have u : ¬ Mixed L i k := fun m => (mem_erase.mp hk).1
    (h.pair hx he m hm)
  have b := single_le_sum (s := univ.erase j) (f := fun a => L i a*x a)
    (fun a _ => mul_nonneg (h.form.2 i a).cell.nn (hx a)) hk
  have kx := le_mul_of_one_le_left (hx k) (at_least_one h.form z u)
  have v : x k < ext L x i j := by unfold ext; linarith
  have w : x k < x i :=
    kx.trans_lt (by linarith [h.row hx he i k,h.pos i])
  rw [ht] at hy
  exact mul_le_mul_of_nonneg_left (hy k (lt_min w (v.trans_le hij))) z.le

omit [DecidableEq I] in
lemma early_step (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    {t : ℝ} (ht : ∀ u v, Mixed L u v → t ≤ x u)
    {y : I → ℝ} (hy : ∀ k, x k < t → y k ≤ x k) (u : I) (hu : x u < t) :
    supply d L y u ≤ x u := by
  refine le_trans ?_ (congrFun he u).le
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k _
  rcases (h.form.2 u k).cell.nn.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_mul]
  have b := at_least_one h.form z (fun w => hu.not_ge (ht _ _ w))
  have v := (le_mul_of_one_le_left (hx k) b).trans_lt (show L u k*x k < x u by linarith [h.row hx he u k,h.pos u])
  exact mul_le_mul_of_nonneg_left (hy k (v.trans hu)) z.le

omit [DecidableEq I] in
lemma average (h : Ready G L d) (he : supply d L x = x)
    {p r : ℝ} {y z : I → ℝ} (hb : ∀ k, p*y k + r*z k ≤ (p+r)*x k) (u : I) :
    p*supply d L y u + r*supply d L z u ≤ (p+r)*x u := by
  have w := sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hb k) (h.form.2 u k).cell.nn
  have e : (p+r)*x u = (p+r)*supply d L x u := by rw [he]
  rw [e]
  simp only [supply, mul_add, mul_sum] at *
  simp only [mul_left_comm (L u _), sum_add_distrib] at w
  linarith


/-- Choose a mixed pair whose first endpoint has least weight among
all vertices incident to a mixed edge. -/
theorem branch (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) (hs : ∀ u v, Mixed L u v → x i ≤ x u) :
    (∃ y, 0 ≤ y ∧ supply (reset d i j) (turn L i j (G.q i j)) y = y ∧ ∑ a, y a ≤ ∑ a, x a) ∨
    (∃ z, 0 ≤ z ∧ supply (reset d j i) (turn L j i (G.q j i)) z = z ∧ ∑ a, z a ≤ ∑ a, x a) := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have rev : Mixed L j i := ⟨hm.2,hm.1⟩
  have small := hs _ _ rev
  obtain ⟨p,r,hp,hr,⟨bj,cp⟩,⟨bi,cr⟩⟩ :=
    ration_prices (h.mixed i j hm) hm.1 hm.2 (h.row hx he i j) (h.row hx he j i)
  rw [← ext_eq he j i] at bj cp cr
  rw [← ext_eq he i j] at bi cr cp
  rw [G.symm i j] at cr
  let P := fun y z : I → ℝ => (∀ k, x k < x i → y k ≤ x k ∧ z k ≤ x k) ∧
    y j ≤ ext L x j i ∧ z i ≤ ext L x i j
  have cl : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2} := by
    unfold P
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_) ?_
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
  have start : P 0 0 := by
    have nn (u v : I) : 0 ≤ ext L x u v := add_nonneg zero_le_one
      (sum_nonneg fun k _ => mul_nonneg (h.form.2 u k).cell.nn (hx k))
    exact ⟨fun k _ => ⟨hx k,hx k⟩,nn _ _,nn _ _⟩
  apply supply_bound (fun u v => ((turned h.form e).2 u v).cell)
    (fun u v => ((turned h.form e.symm).2 u v).cell)
    (reset_pos h i j) (reset_pos h j i) hp hr hx P cl start
  intro y z _ _ hP hb
  have sy (k) (hk : x k < x i) := (hP.1 k hk).1
  have sz (k) (hk : x k < x i) := (hP.1 k hk).2
  have ay := ext_turn (L := L) (d := d) e (G.q i j) y
  have az := ext_turn (L := L) (d := d) e.symm (G.q j i) z
  have ey := early_ext h hx he rev bj (min_eq_right small).symm sy
  have ez := early_ext h hx he hm bi (min_eq_left small).symm sz
  constructor
  · refine ⟨?_,ay.2.trans_le ey,az.2.trans_le ez⟩
    intro k hk
    have ki : k ≠ i := fun t => hk.ne (congrArg x t)
    have kj : k ≠ j := fun t => (hk.trans_le small).ne (congrArg x t)
    rw [untouched k ki kj, untouched k kj ki]
    exact ⟨early_step h hx he hs sy k hk,early_step h hx he hs sz k hk⟩
  · intro k
    by_cases ki : k = i
    · subst k
      rw [ay.1,az.2]
      have yi := early_ext h hx he hm bi (min_eq_left small).symm sy
      have w := mul_le_mul_of_nonneg_left hP.2.1 (mul_nonneg hp.le (Nat.cast_nonneg (G.q i j)))
      linarith [mul_le_mul_of_nonneg_left yi hp.le, mul_le_mul_of_nonneg_left ez hr.le]
    by_cases kj : k = j
    · subst k
      rw [ay.2,az.1]
      have zj := early_ext h hx he rev bj (min_eq_right small).symm sz
      have w := mul_le_mul_of_nonneg_left hP.2.2 (mul_nonneg hr.le (Nat.cast_nonneg (G.q j i)))
      linarith [mul_le_mul_of_nonneg_left ey hp.le, mul_le_mul_of_nonneg_left zj hr.le]
    rw [untouched k ki kj, untouched k kj ki]
    exact average h he hb k

#print axioms early_ext
#print axioms turned
#print axioms branch
end Replication.GraphMargin
end

/- From GraphOrder.lean -/
/-!
# Orders and weighted paths

Each edge points from the earlier to the later vertex. The natural
recursion counts paths ending at a vertex, including its singleton
path. Extending a path along an edge multiplies its weight by the
edge's own forbidden length minus one.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

universe u
variable {I : Type u} [Fintype I]

omit [Fintype I] in
def ordered (G : Graph I) (f : I → ℕ) (i j : I) : ℝ :=
  if f j < f i then G.q i j else 0

omit [Fintype I] in
theorem order_form (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    Form G (ordered G f) := by
  refine ⟨fun i => by simp [ordered], fun i j => ?_⟩
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simpa [ordered, h, not_lt.mpr h.le] using pure (G.q i j)
  · obtain rfl := hf h
    simpa [ordered, G.diag] using pure 0
  · rw [G.symm]
    simpa [ordered, h, not_lt.mpr h.le] using (pure (G.q j i)).swap

/-- Path weight by last vertex. The term 1 counts the singleton path. -/
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

theorem paths_fixed (G : Graph I) (f : I → ℕ) :
    step (ordered G f) (fun i => (paths G f i : ℝ)) = fun i => (paths G f i : ℝ) := by
  funext i
  unfold step
  conv_rhs => rw [paths]
  push_cast
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro j _
  by_cases h : f j < f i <;> simp [ordered, h]

theorem order_feasible (G : Graph I) (f : I → ℕ) (_hf : Function.Injective f) :
    ∃ n : I → ℕ, step (ordered G f) (fun i => (n i:ℝ)) = fun i => (n i:ℝ) :=
  ⟨paths G f, paths_fixed G f⟩

/-- The triangular equations determine all real coordinates, without sign assumptions. -/
theorem order_unique (G : Graph I) (f : I → ℕ) {x y : I → ℝ}
    (hx : step (ordered G f) x = x) (hy : step (ordered G f) y = y) : x = y := by
  funext i
  induction i using (measure f).wf.induction with
  | h i ih =>
    refine (congrFun hx i).symm.trans (Eq.trans ?_ (congrFun hy i))
    unfold step
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [ih j e]
    · simp [ordered, e]

theorem order_eq_paths (G : Graph I) (f : I → ℕ) {x : I → ℝ}
    (hx : step (ordered G f) x = x) : x = fun i => (paths G f i : ℝ) :=
  order_unique G f hx (paths_fixed G f)

/-- A path ending at i is either a singleton, or an earlier endpoint j,
a choice of one of the q edge labels, and a path ending at j. There are
no extensions along a nonedge, since it offers no label. -/
def Route {V : Type u} (G : Graph V) (f : V → ℕ) (i : V) : Type u :=
  Unit ⊕ Σ j : V, if _h : f j < f i then Fin (G.q i j) × Route G f j else ULift.{u} Empty
termination_by f i

theorem route_count (G : Graph I) (f : I → ℕ) (i : I) :
    Finite (Route G f i) ∧ ∀ [Fintype (Route G f i)], Fintype.card (Route G f i) = paths G f i := by
  induction i using (measure f).wf.induction with
  | h i ih =>
    let T := fun j : I => if f j < f i then Fin (G.q i j) × Route G f j else ULift.{u} Empty
    haveI ht (j : I) : Finite (T j) := by
      unfold T
      split
      · rename_i e
        haveI := (ih j e).1
        infer_instance
      · infer_instance
    have he : Route G f i = (Unit ⊕ Σ j, T j) := by
      rw [Route]
      simp only [T, dite_eq_ite]
    rw [he]
    classical
    letI ti (j) : Fintype (T j) := Fintype.ofFinite _
    letI canonical : Fintype (Unit ⊕ Σ j, T j) := inferInstance
    refine ⟨inferInstance, ?_⟩
    intro inst
    rw [Subsingleton.elim inst canonical]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit, paths]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · haveI : Finite (Route G f j) := (ih j e).1
      letI := Fintype.ofFinite (Route G f j)
      rw [dite_eq_left e]
      have eq : T j = (Fin (G.q i j) × Route G f j) := ite_eq_left e
      exact (Fintype.card_congr (Equiv.cast eq)).trans (by simp [(ih j e).2])
    · rw [dite_eq_right e]
      have eq : T j = ULift.{u} Empty := ite_eq_right e
      exact (Fintype.card_congr (Equiv.cast eq)).trans (by simp)

theorem total_paths (G : Graph I) (f : I → ℕ) :
    ∃ ft : Fintype (Σ i, Route G f i), @Fintype.card _ ft = ∑ i, paths G f i := by
  classical
  haveI hf (i : I) : Finite (Route G f i) := (route_count G f i).1
  letI tf (i : I) : Fintype (Route G f i) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => (route_count G f i).2

#print axioms route_count
#print axioms total_paths
#print axioms order_form
#print axioms paths_fixed
#print axioms order_feasible
#print axioms order_unique
#print axioms order_eq_paths
end Replication.GraphMargin
end

/- From GraphSort.lean -/
/-!
# Extracting a vertex order from a pure graph form

An interaction with zero reverse loss has forward loss exactly q.
Every edge therefore increases the positive fixed point strictly.
Ranking its entries with arbitrary tie breaking recovers the orientation.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem Pattern.zero_reverse {q : ℕ} {l : ℝ} (h : Pattern q l 0) : l = q := by
  obtain ⟨s,hl,hk⟩ := h
  have hc : s.c = 0 := by simpa using hk.symm
  have ⟨ha,hd⟩ : s.a = 1 ∧ s.d = 1 := by simpa [hc] using s.det
  have left := s.left
  have outside := s.outside
  simp only [budget, one_mul, ha, hc, hd] at left outside
  have hb : s.b = q := by omega
  simpa [ha,hb] using hl

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

/-- Break ties in a finite sequence while preserving every strict comparison. -/
private theorem rank_entries (x : I → ℝ) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, x i < x j → f i < f j := by
  let e := Fintype.equivFin I
  let S := fun i => univ.filter fun j => x j < x i
  let f := fun i => (S i).card * Fintype.card I + (e i).val
  have ordered_lt (i j : I) (h : x i < x j) : f i < f j := by
    have sub : S i ⊆ S j := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩
    have small : (S i).card < (S j).card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset sub).mpr
        ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,fun hi => lt_irrefl _ (mem_filter.mp hi).2⟩
    have cmp := Nat.mul_le_mul_right (Fintype.card I) small
    rw [Nat.succ_mul] at cmp
    unfold f
    have lim := (e i).isLt
    omega
  refine ⟨f,?_,ordered_lt⟩
  intro i j he
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · exact ((ordered_lt i j h).ne he).elim
  · have same : S i = S j := by simp only [S, h]
    unfold f at he
    rw [same] at he
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  · exact ((ordered_lt j i h).ne he.symm).elim

/-- In a pure feasible form each nonzero incoming loss comes from a
strictly earlier vertex in the order of the fixed point. -/
theorem sort_pure (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (hp : ∀ i j, ¬ Mixed L i j) :
    ∃ f : I → ℕ, Function.Injective f ∧ L = ordered G f := by
  obtain ⟨f,hf,rank⟩ := rank_entries x
  have back (i j : I) (hij : f i ≤ f j) : L i j = 0 := by
    refine le_antisymm (le_of_not_gt fun hl => ?_) (h.2 i j).cell.nn
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun hk => hp i j ⟨hl,hk⟩) (h.2 j i).cell.nn
    have eq := Pattern.zero_reverse (z ▸ h.2 i j)
    have natpos : 0 < G.q i j := by rw [eq] at hl; exact_mod_cast hl
    have one : 1 ≤ L i j := by rw [eq]; exact_mod_cast (show 1 ≤ G.q i j from natpos)
    have single := single_le_sum (s := univ) (f := fun k => L i k * x k)
      (fun k _ => mul_nonneg (h.2 i k).cell.nn (hx k)) (mem_univ j)
    apply hij.not_gt
    apply rank
    have row := congrFun he i
    unfold step at row
    linarith [le_mul_of_one_le_left (hx j) one]
  refine ⟨f,hf,?_⟩
  funext i j
  unfold ordered
  split
  · rename_i e
    exact Pattern.zero_reverse (back j i e.le ▸ h.2 i j)
  · rename_i e
    exact back i j (le_of_not_gt e)

#print axioms Pattern.zero_reverse
#print axioms sort_pure
end Replication.GraphMargin
end

/- From GraphNormal.lean -/
/-!
# Reduction of every feasible form to an ordered path count
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {G : Graph I} {L : I → I → ℝ}

open scoped Classical in
def active (L : I → I → ℝ) : Finset I := univ.filter fun u => ∃ v, Mixed L u v

lemma mem_active (i : I) : i ∈ active L ↔ ∃ j, Mixed L i j := by
  classical
  simp [active]

lemma decreases [DecidableEq I] {x d : I → ℝ} (h : Ready G L d) (hx : 0 ≤ x)
    (he : supply d L x = x) {i j : I} (hm : Mixed L i j) (Q : ℕ) :
    (active (turn L i j Q)).card < (active L).card := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have sub : active (turn L i j Q) ⊆ (active L).erase i := by
    intro u hu
    obtain ⟨v,hv⟩ := (mem_active u).mp hu
    rcases fewer e hv with ⟨m,ne⟩|⟨m,_,ne⟩
    · exact mem_erase.mpr ⟨ne,(mem_active _).mpr ⟨v,m⟩⟩
    · exact (ne (h.pair hx he m hm)).elim
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem ((mem_active i).mpr ⟨j,hm⟩))

/-- Minimize the number of vertices incident to two-way edges
within the given budget. Every remaining interaction then points forward. -/
theorem supplied_normal (G : Graph I) (L : I → I → ℝ) (x d : I → ℝ)
    (h : Ready G L d) (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i := by
  classical
  let P := fun s : Finset I => ∃ A y b, Ready G A b ∧ 0 ≤ y ∧ supply b A y = y ∧
    (∑ i, y i) ≤ (∑ i, x i) ∧ active A = s
  obtain ⟨y,hy,hyx,ey⟩ := supply_below (fun a b => (h.form.2 a b).cell) h.pos hx hs
  have init : P (active L) := ⟨L,y,d,h,hy,ey,sum_le_sum (fun i _ => hyx i),rfl⟩
  obtain ⟨s,ms,minimal⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨active L, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),init⟩⟩
  obtain ⟨A,z,c,ha,hz,ez,hc,eq⟩ := (mem_filter.mp ms).2
  subst s
  have no_mixed : ∀ u v, ¬ Mixed A u v := by
    intro u v m
    obtain ⟨i,hi,mi⟩ := exists_min_image (active A) z ⟨u,(mem_active _).mpr ⟨v,m⟩⟩
    obtain ⟨j,mj⟩ := (mem_active i).mp hi
    have best (a b : I) (w : Mixed A a b) : z i ≤ z a := mi a ((mem_active a).mpr ⟨b,w⟩)
    have impossible (a b : I) (w : Mixed A a b)
        (y : I → ℝ) (nn : 0 ≤ y) (e : supply (reset c a b) (turn A a b (G.q a b)) y = y)
        (le : ∑ k, y k ≤ ∑ k, z k) : False := by
      have good : P (active (turn A a b (G.q a b))) :=
        ⟨_,_,_,ready_turn ha hz ez w,nn,e,le.trans hc,rfl⟩
      exact (decreases ha hz ez w (G.q a b)).not_ge
        (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),good⟩))
    rcases branch ha hz ez mj best with ⟨w,n,e,k⟩|⟨w,n,e,k⟩
    · exact impossible i j mj w n e k
    · exact impossible j i ⟨mj.2,mj.1⟩ w n e k
  have unit : step A z ≤ z := by
    intro i
    exact (add_le_add (ha.pure i (no_mixed i)) le_rfl).trans_eq (congrFun ez i)
  obtain ⟨w,hw,hwz,ew⟩ := fixed_below (fun i j => (ha.form.2 i j).cell) hz unit
  obtain ⟨t,ht,rfl⟩ := sort_pure ha.form hw ew no_mixed
  rw [order_eq_paths G t ew] at hwz
  exact ⟨t,ht,(sum_le_sum fun i _ => hwz i).trans hc⟩

theorem normal (G : Graph I) (L : I → I → ℝ) (x : I → ℝ)
    (h : Form G L) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i :=
  supplied_normal G L x _ (unit_ready h) hx hs

#print axioms supplied_normal

#print axioms decreases
#print axioms normal
end Replication.GraphMargin
end

/- From GraphSupport.lean -/
/-!
# Sparsity for graph margins

Choose a smallest set of columns which achieves all row bounds at no
greater cost. A linear relation on it permits a cost-nonincreasing
perturbation up to the first zero coefficient. Thus the columns are
independent. If every column wins on at most one row, each row must
receive exactly one of the remaining columns.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
private theorem direction (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) :
    ∃ d : J → ℝ, (∀ i, ∑ j ∈ s, g i j * d j = 0) ∧
      0 ≤ ∑ j ∈ s, d j ∧ ∃ j ∈ s, 0 < d j := by
  obtain ⟨d, hzero, j, hj, hdj⟩ := not_linearIndepOn_finset_iff.mp h
  have hrow (i : I) : ∑ k ∈ s, g i k * d k = 0 := by
    simpa! only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_comm]
      using congrFun hzero i
  by_cases hd : 0 ≤ ∑ k ∈ s, d k
  · refine ⟨d, hrow, hd, ?_⟩
    by_contra! hbad
    exact hdj ((sum_eq_zero_iff_of_nonpos hbad).mp ((sum_nonpos hbad).antisymm hd) j hj)
  · refine ⟨fun k => -d k, fun i => ?_, ?_, ?_⟩
    · simp only [mul_neg, sum_neg_distrib, hrow, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonneg.mpr (le_of_not_ge hd)
    · by_contra! hbad
      exact hd (sum_nonneg fun k hk => neg_nonpos.mp (hbad k hk))

omit [Fintype I] [Fintype J] in
private theorem eliminate [DecidableEq J] (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) (v : J → ℝ)
    (hv : ∀ j ∈ s, 0 ≤ v j) :
    ∃ j ∈ s, ∃ w : J → ℝ, (∀ k ∈ s.erase j, 0 ≤ w k) ∧
      (∑ k ∈ s.erase j, w k) ≤ ∑ k ∈ s, v k ∧
      ∀ i, ∑ k ∈ s.erase j, g i k * w k = ∑ k ∈ s, g i k * v k := by
  obtain ⟨d, hrow, hcost, k, hk, hdk⟩ := direction g s h
  obtain ⟨j, hj, hm⟩ := exists_min_image (s.filter fun k => 0 < d k)
    (fun k => v k / d k) ⟨k, mem_filter.mpr ⟨hk,hdk⟩⟩
  obtain ⟨hjs, hdj⟩ := mem_filter.mp hj
  let t := v j / d j
  have ht : 0 ≤ t := div_nonneg (hv j hjs) hdj.le
  let w := fun k => v k - t * d k
  have hw : w j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hdj.ne').symm
  refine ⟨j, hjs, w, ?_, ?_, ?_⟩
  · intro a ha
    have has := (mem_erase.mp ha).2
    apply sub_nonneg.mpr
    by_cases hda : 0 < d a
    · exact (le_div_iff₀ hda).mp (hm a (mem_filter.mpr ⟨has,hda⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hda)).trans (hv a has)
  · rw [sum_erase s hw]
    simp only [w, sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht hcost)
  · intro i
    rw [sum_erase s (a := j) (f := fun k => g i k * w k) (by simp only [hw, mul_zero])]
    calc
      _ = ∑ k ∈ s, (g i k * v k - t * (g i k * d k)) := by
        apply sum_congr rfl
        intro a _
        unfold w
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hrow, mul_zero, sub_zero]

/-- All totals can be preserved with at most as many columns as rows,
without increasing the sum of weights. This part allows arbitrary signs. -/
theorem sparse (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u) :
    ∃ (s : Finset J) (v : J → ℝ), s.card ≤ Fintype.card I ∧
      (∀ j ∈ s, 0 ≤ v j) ∧ (∑ j ∈ s, v j) ≤ ∑ j, u j ∧
      ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j := by
  classical
  let P := fun s : Finset J => ∃ v : J → ℝ, (∀ j ∈ s, 0 ≤ v j) ∧
    (∑ j ∈ s, v j) ≤ ∑ j, u j ∧ ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j
  have all : P univ := ⟨u, fun j _ => hu j, le_rfl, fun _ => rfl⟩
  obtain ⟨s, hs, hm⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), all⟩⟩
  obtain ⟨v, hv, hc, hr⟩ := (mem_filter.mp hs).2
  refine ⟨s,v,?_,hv,hc,hr⟩
  have hind : LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J) := by
    by_contra h
    obtain ⟨j, hj, w, hw, hwc, hwr⟩ := eliminate g s h v hv
    have hs' : P (s.erase j) :=
      ⟨w, hw, hwc.trans hc, fun i => (hwr i).trans (hr i)⟩
    exact (card_erase_lt_of_mem hj).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hs'⟩))
  have basis : LinearIndependent ℝ (fun (j : s) i => g i j.val) := hind
  simpa only [Fintype.card_coe, Module.finrank_pi] using basis.fintype_card_le_finrank

/-- With one possible winner per column and positive totals, compression
gives exactly one distinct winning column for each row. -/
theorem compress (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u)
    (hw : ∀ i, 1 ≤ ∑ j, g i j * u j)
    (hs : ∀ i k j, 0 < g i j → 0 < g k j → i = k) :
    ∃ (f : I → J) (x : I → ℝ), Function.Injective f ∧ (∀ i, 0 < g i (f i)) ∧
      0 ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j ∧ ∀ i, 1 ≤ ∑ k, g i (f k) * x k := by
  classical
  obtain ⟨s, v, hcard, hv, hc, hr⟩ := sparse g u hu
  have winner (i : I) : ∃ j ∈ s, 0 < g i j := by
    by_contra! h
    have hn : ∑ j ∈ s, g i j * v j ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (h j hj) (hv j hj)
    rw [hr] at hn
    exact not_lt_of_ge hn (zero_lt_one.trans_le (hw i))
  choose f hf hpos using winner
  have hinj : Function.Injective f := by
    intro i k h
    exact hs i k (f k) (h ▸ hpos i) (hpos k)
  have heq : univ.image f = s := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hf i
    · rw [card_image_of_injective _ hinj, card_univ]
      exact hcard
  refine ⟨f, fun i => v (f i), hinj, hpos, fun i => hv _ (hf i), ?_, ?_⟩
  · rw [← heq, sum_image hinj.injOn] at hc
    exact hc
  · intro i
    have e := hr i
    rw [← heq, sum_image hinj.injOn] at e
    exact (hw i).trans e.ge

#print axioms sparse
#print axioms compress
end Replication.GraphMargin
end

/- From GraphTables.lean -/
/-!
# Reduction from arbitrary score tables to one probe per vertex

Positive single gains are bounded by one. There is no lower bound on
negative gains. A graph specifies an individual forbidden length per pair.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- All words through the specified length, including repeated probes. -/
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

/-- Every positive margin, scaled to unit totals, admits a bounded graph form. -/
theorem reduce_table (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (u : J → ℝ) (hu : 0 ≤ u) (hw : ∀ i, 1 ≤ ∑ j, g i j * u j) :
    ∃ L x, Form G L ∧ 0 ≤ x ∧ step L x ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j := by
  classical
  obtain ⟨f,x,_,hf,hx,hc,hr⟩ := compress g u hu hw hg.single
  let U : I → I → ℝ := fun i j => (if i = j then 1 else 0) - g i (f j) / g i (f i)
  have hn (i j : I) : 0 ≤ U i j := by
    by_cases e : i = j
    · subst j
      simp [U, (hf i).ne']
    · have z : g i (f j) ≤ 0 := le_of_not_gt fun h => e (hg.single _ _ _ h (hf j))
      simpa [U,e] using neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg z (hf i).le)
  have hs : step U x ≤ x := by
    intro i
    have z : 1 ≤ (∑ j, g i (f j) * x j) / g i (f i) :=
      (one_le_div (hf i)).mpr ((hg.cap i _).trans (hr i))
    have e : ∑ j, U i j * x j = x i - (∑ j, g i (f j) * x j) / g i (f i) := by
      simp [U,sub_mul,ite_mul,sum_sub_distrib,div_mul_eq_mul_div]
      simp only [div_eq_mul_inv, sum_mul]
    unfold step
    rw [e]
    linarith
  have aux (i k : I) (e : i ≠ k) (m n : ℕ)
      (h : g i (f i) * m + g i (f k) * n ≤ 0) : (m:ℝ) ≤ U i k * n := by
    simp only [U, ite_eq_right e, zero_sub, neg_mul, div_mul_eq_mul_div, ← neg_div]
    apply (le_div_iff₀ (hf i)).mpr
    linarith
  have hb (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let w := fun j => (if j = f i then m else 0) + (if j = f k then n else 0)
    have z := hg.block i k e w (by simpa [w,sum_add_distrib] using hm)
    simp [w,mul_add,mul_ite,sum_add_distrib] at z
    exact z.imp (aux i k e m n) (fun h => aux k i e.symm n m (by rwa [add_comm]))
  obtain ⟨L,hL,h⟩ := refine_table G U x hn hs hx hb
  exact ⟨L,x,hL,hx,h,hc⟩

variable [DecidableEq I]

def gains (L : I → I → ℝ) (i j : I) : ℝ := (if i = j then 1 else 0) - L i j

theorem gains_sum (L : I → I → ℝ) (x : I → ℝ) (i : I) :
    ∑ j, gains L i j * x j = x i - ∑ j, L i j * x j := by
  simp [gains,sub_mul,ite_mul,sum_sub_distrib]

theorem legal_gains {G : Graph I} {L : I → I → ℝ} (h : Form G L) :
    Legal G (gains L) := by
  have hn (i j) := (h.2 i j).cell.nn
  have only (i j) (e : 0 < gains L i j) : i = j := by
    by_contra z
    simp only [gains, ite_eq_right z] at e
    linarith [hn i j]
  refine ⟨fun i j => ?_, fun i k j a b => (only i j a).trans (only k j b).symm, ?_⟩
  · unfold gains
    split <;> linarith [hn i j]
  intro i k e w hw
  have z := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ ({i,k} : Finset I)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair e] at z
  have neg (u v : I) (ht : (w u:ℝ) ≤ L u v * w v) :
      (∑ j, gains L u j * (w j:ℝ)) ≤ 0 := by
    rw [gains_sum]
    exact sub_nonpos.mpr (ht.trans (single_le_sum (f := fun j => L u j * (w j:ℝ))
      (fun j _ => mul_nonneg (hn u j) (Nat.cast_nonneg _)) (mem_univ v)))
  exact ((h.2 i k).blocks _ _ (z.trans hw)).imp (neg i k) (neg k i)

#print axioms reduce_table
#print axioms legal_gains
#print axioms gains_sum
end Replication.GraphMargin
end

/- From GraphOptimum.lean -/
/-!
# The optimal margin from path counts

The normalization hypothesis in this module isolates the graph argument
from the optimization over arbitrary finite probe sets. The ordering,
its legal score table, its integer word and its probability distribution
are chosen before the competing experiment.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]

private theorem div_total {J : Type*} [Fintype J] (a : J → ℝ) (c : ℝ) :
    (∑ j, a j) / c = ∑ j, a j / c := by
  simp only [div_eq_mul_inv, sum_mul]

def Cheapest (G : Graph I) (f : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ t : I → ℕ, Function.Injective t →
    ∑ i, paths G f i ≤ ∑ i, paths G t i

/-- Natural path counts admit a minimum even with unbounded rank labels. -/
theorem exists_cheapest (G : Graph I) : ∃ f, Cheapest G f := by
  let P := fun n : ℕ => ∃ f : I → ℕ, Function.Injective f ∧ ∑ i, paths G f i = n
  have hex : ∃ n, P n := by
    let e := Fintype.equivFin I
    exact ⟨_,fun i => (e i).val,fun _ _ h => e.injective (Fin.ext h),rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec hex
  refine ⟨f,hf,fun t ht => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨t,ht,rfl⟩

/-- Every ordered gain table gives exactly one net unit on each row. -/
theorem unit_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1 := by
  rw [gains_sum (ordered G f) (fun j => (paths G f j : ℝ))]
  have he := congrFun (paths_fixed G f) i
  unfold step at he
  linarith

/-- The same word is componentwise least among all strict wins on this table. -/
theorem least_word (G : Graph I) (f : I → ℕ) (w : I → ℕ)
    (hw : ∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) :
    ∀ i, paths G f i ≤ w i := by
  intro i
  induction i using (measure f).wf.induction with
  | h i ih =>
    have hrow := hw i
    rw [gains_sum (ordered G f) (fun j => (w j : ℝ)), sub_pos] at hrow
    have hlt : (∑ j, if f j < f i then G.q i j * w j else 0) < w i := by
      simp only [ordered, ite_mul, zero_mul] at hrow
      exact_mod_cast hrow
    rw [paths, add_comm]
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (sum_le_sum ?_) hlt
    intro j _
    by_cases e : f j < f i
    · rw [dite_eq_left e, ite_eq_left e]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

def weight (G : Graph I) (f : I → ℕ) : ℝ := ∑ i, (paths G f i : ℝ)

def frequency (G : Graph I) (f : I → ℕ) (i : I) : ℝ :=
  (paths G f i : ℝ) / weight G f

theorem weight_pos [Nonempty I] (G : Graph I) (f : I → ℕ) : 0 < weight G f := by
  apply sum_pos _ univ_nonempty
  intro i _
  have hi : 0 < paths G f i := by rw [paths]; omega
  exact_mod_cast hi

theorem probability [Nonempty I] (G : Graph I) (f : I → ℕ) :
    frequency G f ∈ stdSimplex ℝ I := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (weight_pos G f).le, ?_⟩
  simp only [frequency, ← div_total]
  exact div_self (weight_pos G f).ne'

theorem normalized_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f := by
  simp only [frequency, ← mul_div_assoc, ← div_total, unit_totals]

/-- A single order certifies the optimum against all finite legal tables.
The shortest-word conclusion concerns only the indicated attaining table. -/
structure Optimal (G : Graph I) (f : I → ℕ) : Prop where
  cheapest : Cheapest G f
  positive : 0 < weight G f
  legal : Legal G (gains (ordered G f))
  word : ∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1
  least : ∀ w : I → ℕ, (∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) →
    ∀ i, paths G f i ≤ w i
  simplex : frequency G f ∈ stdSimplex ℝ I
  attains : ∀ i, ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f
  upper : ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
    ∀ p ∈ stdSimplex ℝ J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / weight G f

/-- Convert the graph reduction into an attained upper bound on every
continuous margin, with no a priori bound on the number of probes. -/
theorem optimum [Nonempty I] (G : Graph I)
    (normal : ∀ (L : I → I → ℝ) (x : I → ℝ), Form G L → 0 ≤ x → step L x ≤ x →
      ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i) :
    ∃ f, Optimal.{u,v} G f := by
  obtain ⟨f,hf⟩ := exists_cheapest G
  refine ⟨f,hf,weight_pos G f,legal_gains (order_form G f hf.1),
    unit_totals G f, least_word G f, probability G f, normalized_totals G f, ?_⟩
  intro J _ g hg p hp δ hw
  rcases le_or_gt δ 0 with h|h
  · exact h.trans (div_nonneg zero_le_one (weight_pos G f).le)
  let u := fun j => p j / δ
  have hu : 0 ≤ u := fun j => div_nonneg (hp.1 j) h.le
  have hw' (i : I) : 1 ≤ ∑ j, g i j * u j := by
    simp only [u, ← mul_div_assoc, ← div_total]
    exact (one_le_div h).mpr (hw i)
  obtain ⟨L,x,hL,hx,hs,hcost⟩ := reduce_table G g hg u hu hw'
  obtain ⟨t,ht,hbound⟩ := normal L x hL hx hs
  have cheap : weight G f ≤ weight G t := by
    unfold weight
    exact_mod_cast hf.2 t ht
  have total : ∑ j, u j = 1 / δ := by simp only [u, ← div_total, hp.2]
  have bound := cheap.trans (hbound.trans (hcost.trans_eq total))
  apply (le_div_iff₀ (weight_pos G f)).mpr
  rw [mul_comm]
  exact (le_div_iff₀ h).mp bound

#print axioms exists_cheapest
#print axioms unit_totals
#print axioms least_word
#print axioms probability
#print axioms normalized_totals
#print axioms optimum
end Replication.GraphMargin
end

/- From Fiber.lean -/
/-!
# Robust mixtures for a score catalogue

A witness must remain a probability and dominate the target after every
allowed displacement of its weights. Displacements range over the convex hull
of a finite balanced list containing zero. The protected targets form the
ordinary downward hull of an explicit new catalogue up to a sharp mass cap.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J E : Type*} [Fintype I] [Fintype E] [Nonempty E]

/-- Expected scores. The same linear map acts on signed perturbations. -/
def mean (f : I → J → ℝ) (p : I → ℝ) (j : J) : ℝ := ∑ i, p i * f i j

/-- A finite family of changes to the weights, preserving total mass. -/
structure Moves (I E : Type*) [Fintype I] where
  step : E → I → ℝ
  balance : ∀ e, ∑ i, step e i = 0
  idle : ∃ e, ∀ i, step e i = 0

def loss (g : E → ℝ) : ℝ := univ.sup' univ_nonempty (fun e => -g e)

lemma loss_le {g : E → ℝ} {a : ℝ} (h : ∀ e, -g e ≤ a) : loss g ≤ a :=
  sup'_le _ _ fun e _ => h e

lemma le_loss (g : E → ℝ) (e : E) : -g e ≤ loss g :=
  le_sup' (fun a => -g a) (mem_univ e)

lemma attain (g : E → ℝ) : ∃ e, loss g = -g e := by
  obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun e => -g e)
  exact ⟨e, he⟩

/-- The loss bound holds over the entire convex hull, with an attaining vertex. -/
lemma test_loss (g : E → ℝ) {x y r : ℝ} (hr : 0 ≤ r) :
    (∀ q ∈ stdSimplex ℝ E, y ≤ x + r * ∑ e, q e * g e) ↔ y + r * loss g ≤ x := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := attain g
    have hw := h _ (single_mem_stdSimplex ℝ e)
    simp [Pi.single_apply] at hw
    rw [he]
    linarith
  · intro h q hq
    have hw : -loss g ≤ ∑ e, q e * g e := by
      calc
        -loss g = ∑ e, q e * -loss g := by rw [← sum_mul, hq.2, one_mul]
        _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (by linarith [le_loss g e]) (hq.1 e)
    linarith [mul_le_mul_of_nonneg_left hw hr]

namespace Moves
variable (d : Moves I E) (f : I → J → ℝ)

def reserve (i : I) : ℝ := loss (fun e => d.step e i)
def mass : ℝ := ∑ i, d.reserve i
def damage (j : J) : ℝ := loss (fun e => mean f (d.step e) j)

lemma reserve_nonneg (i : I) : 0 ≤ d.reserve i := by
  obtain ⟨e, he⟩ := d.idle
  simpa [reserve, he] using le_loss (fun a => d.step a i) e

lemma damage_nonneg (j : J) : 0 ≤ d.damage f j := by
  obtain ⟨e, he⟩ := d.idle
  simpa [damage, mean, he] using le_loss (fun a => mean f (d.step a) j) e

def displace (p : I → ℝ) (r : ℝ) (q : E → ℝ) (i : I) : ℝ :=
  p i + r * mean d.step q i

omit [Nonempty E] in
lemma total {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I) (r : ℝ) (q : E → ℝ) :
    ∑ i, d.displace p r q i = 1 := by
  simp only [displace, mean, sum_add_distrib, hp.2, ← mul_sum]
  rw [sum_comm]
  simp [← mul_sum, d.balance]

omit [Nonempty E] in
lemma displace_mean (p : I → ℝ) (r : ℝ) (q : E → ℝ) (j : J) :
    mean f (d.displace p r q) j =
      mean f p j + r * ∑ e, q e * mean f (d.step e) j := by
  simp only [mean, displace, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  congr 1
  rw [sum_comm]

/-- Every allowed error must leave a feasible witness. -/
def Safe (y : J → ℝ) (r : ℝ) (p : I → ℝ) : Prop :=
  p ∈ stdSimplex ℝ I ∧ ∀ q ∈ stdSimplex ℝ E,
    d.displace p r q ∈ stdSimplex ℝ I ∧ y ≤ mean f (d.displace p r q)

/-- Exact constraints on one center. Different active errors can control
different probabilities and different scores. -/
theorem safe_iff {y : J → ℝ} {r : ℝ} {p : I → ℝ} (hr : 0 ≤ r) :
    d.Safe f y r p ↔ p ∈ stdSimplex ℝ I ∧ (∀ i, r * d.reserve i ≤ p i) ∧
      ∀ j, y j + r * d.damage f j ≤ mean f p j := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i => ?_, fun j => ?_⟩
    · rw [← zero_add (r * d.reserve i)]
      exact (test_loss _ hr).mp fun q hq => (h q hq).1.1 i
    · apply (test_loss _ hr).mp
      intro q hq
      rw [← d.displace_mean]
      exact (h q hq).2 j
  · rintro ⟨hp, hi, hj⟩
    refine ⟨hp, fun q hq => ⟨⟨fun i => ?_, d.total hp r q⟩, fun j => ?_⟩⟩
    · exact (test_loss (fun e => d.step e i) hr).mpr
        ((zero_add _).trans_le (hi i)) q hq
    · rw [d.displace_mean]
      exact (test_loss _ hr).mpr (hj j) q hq

/-- The fixed part of a protected score, per unit of radius. -/
def offset (j : J) : ℝ := mean f d.reserve j - d.damage f j

def table (r : ℝ) (i : I) (j : J) : ℝ :=
  (1 - r * d.mass) * f i j + r * d.offset f j

def center (r : ℝ) (w : I → ℝ) (i : I) : ℝ :=
  r * d.reserve i + (1 - r * d.mass) * w i

lemma center_ok {r : ℝ} {w : I → ℝ} (hr : 0 ≤ r) (cap : r * d.mass ≤ 1)
    (hw : w ∈ stdSimplex ℝ I) :
    d.center r w ∈ stdSimplex ℝ I ∧ ∀ i, r * d.reserve i ≤ d.center r w i := by
  have lower (i : I) : r * d.reserve i ≤ d.center r w i :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr cap) (hw.1 i))
  refine ⟨⟨fun i => (mul_nonneg hr (d.reserve_nonneg i)).trans (lower i), ?_⟩, lower⟩
  unfold center mass
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.2]
  ring

lemma mean_table {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (r : ℝ) (j : J) :
    mean (d.table f r) w j =
      mean f (d.center r w) j - r * d.damage f j := by
  simp only [mean, table, center, mul_add, add_mul, sum_add_distrib, mul_assoc]
  simp_rw [mul_left_comm (w _) (1 - r * d.mass) _, ← mul_sum, ← sum_mul, hw.2]
  unfold offset mean
  ring

lemma center_of_lower [Nonempty I] {p : I → ℝ} {r : ℝ}
    (hp : p ∈ stdSimplex ℝ I) (low : ∀ i, r * d.reserve i ≤ p i) :
    r * d.mass ≤ 1 ∧ ∃ w ∈ stdSimplex ℝ I, p = d.center r w := by
  have cap : r * d.mass ≤ 1 := by
    rw [mass, mul_sum, ← hp.2]
    exact sum_le_sum fun i _ => low i
  refine ⟨cap, ?_⟩
  rcases cap.eq_or_lt with he|hl
  · classical
    obtain ⟨a⟩ := ‹Nonempty I›
    refine ⟨_, single_mem_stdSimplex ℝ a, ?_⟩
    funext i
    have heq := (sum_eq_sum_iff_of_le (s := univ) (f := fun i => r * d.reserve i)
      (g := p) (fun k _ => low k)).mp (by rw [← mul_sum, hp.2]; exact he)
    simp [center, he, heq i (mem_univ i)]
  · have hpos : 0 < 1 - r * d.mass := sub_pos.mpr hl
    refine ⟨fun i => (p i - r * d.reserve i) / (1 - r * d.mass),
      ⟨fun i => div_nonneg (sub_nonneg.mpr (low i)) hpos.le, ?_⟩, ?_⟩
    · simp_rw [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, hp.2, ← mul_sum, ← div_eq_mul_inv]
      exact div_self hpos.ne'
    · funext i
      unfold center
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]

/-- A protected center exists exactly when the cap and a single ordinary
mixture test hold, including at the cap itself. -/
theorem robust_iff [Nonempty I] {y : J → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (∃ p, d.Safe f y r p) ↔
      r * d.mass ≤ 1 ∧ ∃ w ∈ stdSimplex ℝ I, y ≤ mean (d.table f r) w := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h, low, bound⟩ := (d.safe_iff f hr).mp hp
    obtain ⟨cap, w, hw, rfl⟩ := d.center_of_lower h low
    refine ⟨cap, w, hw, fun j => ?_⟩
    rw [d.mean_table f hw]
    exact le_sub_iff_add_le.mpr (bound j)
  · rintro ⟨cap, w, hw, h⟩
    obtain ⟨hp, low⟩ := d.center_ok hr cap hw
    refine ⟨_, (d.safe_iff f hr).mpr ⟨hp, low, fun j => ?_⟩⟩
    apply le_sub_iff_add_le.mp
    rw [← d.mean_table f hw]
    exact h j

/-- At the mass cap every admissible center is forced. -/
theorem at_cap [Nonempty I] {y : J → ℝ} {r : ℝ} {p : I → ℝ}
    (hr : 0 ≤ r) (cap : r * d.mass = 1) :
    d.Safe f y r p ↔ p = (fun i => r * d.reserve i) ∧ ∀ j, y j ≤ r * d.offset f j := by
  constructor
  · intro h
    obtain ⟨hp, low, hs⟩ := (d.safe_iff f hr).mp h
    obtain ⟨_, w, hw, rfl⟩ := d.center_of_lower hp low
    refine ⟨by funext i; simp [center, cap], fun j => ?_⟩
    have hh := le_sub_iff_add_le.mpr (hs j)
    rw [← d.mean_table f hw] at hh
    simpa [table, cap, mean, ← sum_mul, hw.2] using hh
  · rintro ⟨rfl, h⟩
    apply (d.safe_iff f hr).mpr
    refine ⟨⟨fun i => mul_nonneg hr (d.reserve_nonneg i), by rw [← mul_sum]; exact cap⟩,
      fun _ => le_rfl, fun j => ?_⟩
    have hh := h j
    unfold offset at hh
    unfold mean at *
    simp only [mul_assoc, ← mul_sum]
    linarith

variable {A : Type*} [Fintype A] [Nonempty A] (a : Moves I A)

lemma mean_table_signed (p : I → ℝ) (r : ℝ) (j : J) :
    mean (d.table f r) p j =
      (1 - r * d.mass) * mean f p j + (∑ i, p i) * (r * d.offset f j) := by
  simp only [mean, table, mul_add, sum_add_distrib]
  simp_rw [mul_left_comm (p _) (1 - r * d.mass) _, ← mul_sum, ← sum_mul]

lemma damage_table {r : ℝ} (cap : r * d.mass ≤ 1) (j : J) :
    a.damage (d.table f r) j = (1 - r * d.mass) * a.damage f j := by
  have eval (e : A) : mean (d.table f r) (a.step e) j =
      (1 - r * d.mass) * mean f (a.step e) j := by
    rw [d.mean_table_signed, a.balance, zero_mul, add_zero]
  apply le_antisymm
  · apply loss_le
    intro e
    rw [eval, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_loss (fun b => mean f (a.step b) j) e)
      (sub_nonneg.mpr cap)
  · obtain ⟨e, he⟩ := attain (fun b => mean f (a.step b) j)
    unfold damage
    rw [he, mul_neg, ← eval]
    exact le_loss (fun b => mean (d.table f r) (a.step b) j) e

/-- Any second family sees its own offset discounted by the first
remaining free mass. The two families can have different sizes. -/
theorem two_rounds {r : ℝ} (cap : r * d.mass ≤ 1) (s : ℝ) (i : I) (j : J) :
    a.table (d.table f r) s i j =
      (1 - r * d.mass) * (1 - s * a.mass) * f i j +
      r * d.offset f j + (1 - r * d.mass) * s * a.offset f j := by
  change (1 - s * a.mass) * d.table f r i j +
    s * (mean (d.table f r) a.reserve j - a.damage (d.table f r) j) = _
  rw [d.mean_table_signed, d.damage_table f a cap]
  unfold table offset mass
  ring

/-- With the same family in both rounds the free masses multiply. -/
theorem compose_table {r : ℝ} (cap : r * d.mass ≤ 1) (s : ℝ) :
    d.table (d.table f r) s = d.table f (r + (1 - r * d.mass) * s) := by
  funext i j
  rw [d.two_rounds f d cap]
  unfold table
  ring

/-- Order dependence is a translation independent of the label. -/
theorem order_effect {r s : ℝ} (cr : r * d.mass ≤ 1) (cs : s * a.mass ≤ 1)
    (i : I) (j : J) :
    a.table (d.table f r) s i j - d.table (a.table f s) r i j =
      r * s * (a.mass * d.offset f j - d.mass * a.offset f j) := by
  rw [d.two_rounds f a cr, a.two_rounds f d cs]
  ring

end Moves
#print axioms Moves.safe_iff
#print axioms Moves.robust_iff
#print axioms Moves.at_cap
#print axioms Moves.two_rounds
#print axioms Moves.compose_table
#print axioms Moves.order_effect
end Replication.Fiber
end

/- From FiberDual.lean -/
/-!
# Support tests for robust hiding

Nonnegative observations suffice to test for one common protected
mixture. Their dependence on the required radius is affine.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J]
  [Fintype E] [Nonempty E]

def value (w z : J → ℝ) : ℝ := ∑ j, w j * z j

def height (f : I → J → ℝ) (w : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => value w (f i))

lemma value_le (f : I → J → ℝ) (w : J → ℝ) (i : I) :
    value w (f i) ≤ height f w :=
  le_sup' (fun a => value w (f a)) (mem_univ i)

lemma witness (f : I → J → ℝ) (w : J → ℝ) : ∃ i, height f w = value w (f i) := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => value w (f i))
  exact ⟨i, h⟩

omit [Nonempty I] in
lemma value_mean (f : I → J → ℝ) (p : I → ℝ) (w : J → ℝ) :
    value w (mean f p) = ∑ i, p i * value w (f i) := by
  simp only [value, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma upper (f : I → J → ℝ) {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I)
    (w : J → ℝ) : value w (mean f p) ≤ height f w := by
  rw [value_mean]
  calc
    _ ≤ ∑ i, p i * height f w := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (value_le f w i) (hp.1 i)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

omit [Nonempty I] [Fintype J] in
lemma convex_means (f : I → J → ℝ) : Convex ℝ (mean f '' stdSimplex ℝ I) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨_, convex_stdSimplex ℝ I hp hq ha hb hab, ?_⟩
  funext j
  simp only [mean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, sum_add_distrib, mul_sum]

omit [Nonempty I] [Fintype J] in
lemma compact_means (f : I → J → ℝ) : IsCompact (mean f '' stdSimplex ℝ I) := by
  refine (isCompact_stdSimplex ℝ I).image ?_
  unfold mean
  fun_prop

/-- Separation with no sign restrictions on the scores. -/
theorem support_iff (f : I → J → ℝ) (y : J → ℝ) :
    (∃ w ∈ stdSimplex ℝ I, y ≤ mean f w) ↔
      ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ c hc
    exact le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc j))
      (upper f hp c)
  · intro h
    by_contra hn
    have sep : Disjoint (mean f '' stdSimplex ℝ I) (Set.Ici y) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hle
      exact hn ⟨p, hp, hle⟩
    obtain ⟨L, u, v, hL, huv, hV⟩ := geometric_hahn_banach_compact_closed
      (convex_means f) (compact_means f) (convex_Ici y) isClosed_Ici sep
    have hy : v < L y := hV y Set.self_mem_Ici
    let c : J → ℝ := fun j => L (Pi.single j 1)
    have pos : 0 ≤ c := by
      intro j
      by_contra! bad
      change c j < 0 at bad
      let t := (L y - v) / (-c j)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.le) (neg_nonneg.mpr bad.le)
      have hstep : 0 ≤ (Pi.single j (1 : ℝ) : J → ℝ) :=
        fun i => (single_mem_stdSimplex ℝ j).1 i
      have htV := hV (y + t • (Pi.single j 1 : J → ℝ))
        (le_add_of_nonneg_right (smul_nonneg ht hstep))
      rw [map_add, map_smul, smul_eq_mul] at htV
      change v < L y + t * c j at htV
      have hmul : t * (-c j) = L y - v := div_mul_cancel₀ _ (neg_ne_zero.mpr bad.ne)
      linarith
    have repr (z : J → ℝ) : L z = value c z := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨i, hi⟩ := witness f c
    have hi' : f i ∈ mean f '' stdSimplex ℝ I := by
      refine ⟨_, single_mem_stdSimplex ℝ i, ?_⟩
      funext j
      simp [mean, Pi.single_apply]
    have hiL := hL (f i) hi'
    rw [repr] at hy hiL
    linarith [h c pos]

namespace Moves
variable (d : Moves I E) (f : I → J → ℝ)

/-- Lost supporting value per unit increase of the radius. -/
def cost (c : J → ℝ) : ℝ := d.mass * height f c - value c (d.offset f)

omit [Nonempty I] in
lemma value_table (r : ℝ) (i : I) (c : J → ℝ) :
    value c (d.table f r i) =
      (1 - r * d.mass) * value c (f i) + r * value c (d.offset f) := by
  simp only [value, table, mul_add, mul_sum, sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem height_table {r : ℝ} (cap : r * d.mass ≤ 1) (c : J → ℝ) :
    height (d.table f r) c = height f c - r * d.cost f c := by
  apply le_antisymm
  · apply sup'_le
    intro i _
    rw [d.value_table]
    unfold cost
    linarith [mul_le_mul_of_nonneg_left (value_le f c i) (sub_nonneg.mpr cap)]
  · obtain ⟨i, hi⟩ := witness f c
    apply le_trans _ (value_le (d.table f r) c i)
    rw [d.value_table]
    unfold cost
    rw [hi]
    exact le_of_eq (by ring)

theorem cost_eq (c : J → ℝ) :
    d.cost f c =
      (∑ i, d.reserve i * (height f c - value c (f i))) + value c (d.damage f) := by
  have hd : value c (d.offset f) =
      value c (mean f d.reserve) - value c (d.damage f) := by
    simp only [value, offset, mul_sub, sum_sub_distrib]
  rw [cost, hd, value_mean, mass, sum_mul]
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem cost_nonneg {c : J → ℝ} (hc : 0 ≤ c) : 0 ≤ d.cost f c := by
  rw [d.cost_eq]
  exact add_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (d.reserve_nonneg i) (sub_nonneg.mpr (value_le f c i)))
    (sum_nonneg fun j _ => mul_nonneg (hc j) (d.damage_nonneg f j))

theorem support_robust {y : J → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (∃ p, d.Safe f y r p) ↔
      r * d.mass ≤ 1 ∧ ∀ c : J → ℝ, 0 ≤ c → value c y + r * d.cost f c ≤ height f c := by
  rw [d.robust_iff f hr, support_iff]
  exact and_congr_right fun cap => by simp_rw [d.height_table f cap, le_sub_iff_add_le]

end Moves
#print axioms support_iff
#print axioms Moves.height_table
#print axioms Moves.cost_eq
#print axioms Moves.cost_nonneg
#print axioms Moves.support_robust
end Replication.Fiber
end

/- From GraphMixture.lean -/
/-!
# From a margin bound to a single mixture

A universal bound against probability distributions on probes gives
a common mixture on the rivals, with the same bound on every probe.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset Fiber

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

theorem mixture (g : I → J → ℝ) (b : ℝ)
    (upper : ∀ p ∈ stdSimplex ℝ J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ b) :
    ∃ w ∈ stdSimplex ℝ I, ∀ j, (∑ i, w i * g i j) ≤ b := by
  classical
  let f := fun i j => -g i j
  let y : J → ℝ := fun _ => -b
  suffices hs : ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c by
    obtain ⟨w,hw,le⟩ := (support_iff f y).mpr hs
    refine ⟨w,hw,fun j => ?_⟩
    simpa [mean,f,y,sum_neg_distrib] using le j
  intro c hc
  let s := ∑ j, c j
  obtain ⟨i,_,mi⟩ := exists_min_image univ (fun i => ∑ j, g i j * c j) univ_nonempty
  apply le_trans _ (value_le f c i)
  rcases (show 0 ≤ s from sum_nonneg fun j _ => hc j).eq_or_lt with hz|hz
  · have all := (sum_eq_zero_iff_of_nonneg (s := univ) (f := c) (fun j _ => hc j)).mp hz.symm
    simp [value, show ∀ j, c j = 0 from fun j => all j (mem_univ _)]
  let p := fun j => c j * s⁻¹
  have hp : p ∈ stdSimplex ℝ J := by
    refine ⟨fun j => mul_nonneg (hc j) (inv_nonneg.mpr hz.le), ?_⟩
    simp only [p, ← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  have ub := upper p hp ((∑ j, g i j * c j) / s) (by
    intro k
    simp only [p, ← mul_assoc, ← sum_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mi k (mem_univ _)) (inv_nonneg.mpr hz.le))
  have a := (div_le_iff₀ hz).mp ub
  simp only [value, y, f, mul_neg, sum_neg_distrib, neg_le_neg_iff, ← sum_mul]
  simpa only [s, mul_comm] using a

#print axioms mixture
end Replication.GraphMargin
end

/- From GraphUniform.lean -/
/-!
# Keeping integer lengths in the graph reduction

For unit positive gains, independent minimization of the loss on each
ordered pair only increases the totals. The number of winning slots for
each vertex is unchanged when replacing the resulting losses by graph cells.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Scale all strict inequalities by a common factor to use the
unit-slack refinement, then cancel the scale on the same vector. -/
private theorem refine_strict (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hx : 0 ≤ x)
    (hs : ∀ i, (∑ j, U i j * x j) < x i)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ ∀ i, (∑ j, L i j * x j) < x i := by
  let d := fun i => x i - ∑ j, U i j * x j
  have hd (i : I) : 0 < d i := sub_pos.mpr (hs i)
  let c := 1 + ∑ i, (d i)⁻¹
  have nn (i : I) : 0 ≤ (d i)⁻¹ := (inv_pos.mpr (hd i)).le
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => nn i)
  have scale (A : I → I → ℝ) (i : I) :
      step A (fun j => c * x j) i = 1 + c * ∑ j, A i j * x j := by
    simp only [step,mul_sum,mul_left_comm c]
  have s : step U (fun j => c * x j) ≤ fun j => c * x j := by
    intro i
    have hi : (d i)⁻¹ ≤ c :=
      (single_le_sum (f := fun j => (d j)⁻¹) (fun j _ => nn j) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have ge := mul_le_mul_of_nonneg_right hi (hd i).le
    rw [inv_mul_cancel₀ (hd i).ne'] at ge
    rw [scale]
    unfold d at ge
    linarith
  obtain ⟨L,hL,le⟩ := refine_table G U _ hn s (fun i => mul_nonneg hc.le (hx i)) hb
  refine ⟨L,hL,fun i => ?_⟩
  have h := le i
  rw [scale] at h
  exact lt_of_mul_lt_mul_left (by linarith : c * (∑ j, L i j * x j) < c * x i) hc.le

/-- Uniform positive gains permit replacement by one probe per vertex
without increasing the length of a strict integer win. -/
theorem uniform_reduce (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (unit : ∀ i j, 0 < g i j → g i j = 1) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    ∃ (L : I → I → ℝ) (n : I → ℕ), Form G L ∧
      (∀ i, (∑ j, L i j * (n j:ℝ)) < n i) ∧ (∑ i, n i) ≤ ∑ j, w j := by
  classical
  have wins (i : I) : (univ.filter fun j => 0 < g i j).Nonempty := by
    by_contra h
    have nonpos (j : J) : g i j ≤ 0 :=
      le_of_not_gt fun e => h ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact (hw i).not_ge (sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (nonpos j) (Nat.cast_nonneg _))
  have best (i k : I) : ∃ j, 0 < g k j ∧ ∀ a, 0 < g k a → g i a ≤ g i j := by
    obtain ⟨j,hj,m⟩ := exists_max_image _ (g i) (wins k)
    exact ⟨j,(mem_filter.mp hj).2,fun a ha => m a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  choose f pos high using best
  let U := fun i k => (if i = k then 1 else 0) - g i (f i k)
  have nn (i k) : 0 ≤ U i k := by
    apply sub_nonneg.mpr
    split
    · exact hg.cap _ _
    · rename_i e
      exact le_of_not_gt fun h => e (hg.single _ _ _ h (pos i k))
  have blocked (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let v := fun j => (if j = f k i then m else 0) + (if j = f i k then n else 0)
    have z := hg.block i k e v (by simpa [v,sum_add_distrib] using hm)
    simp [v,mul_add,mul_ite,sum_add_distrib,unit _ _ (pos k i),unit _ _ (pos i k)] at z
    simp only [U,ite_eq_right e,ite_eq_right e.symm]
    rcases z with a | a
    · left; linarith
    · right; linarith
  let n := fun i => ∑ a, if 0 < g i a then w a else 0
  have cost : (∑ i, n i) ≤ ∑ a, w a := by
    unfold n
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    by_cases h : ∃ k, 0 < g k a
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, ite_eq_left hk]
      · intro i _ e
        exact ite_eq_right (fun hi => e (hg.single _ _ _ hi hk))
      · simp
    push Not at h
    simp [not_lt.mpr (h _)]
  have strict (i : I) : (∑ k, U i k * (n k:ℝ)) < n i := by
    rw [← sub_pos, ← gains_sum U (fun k => (n k:ℝ))]
    refine (hw i).trans_le ?_
    simp only [n,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    apply sum_le_sum
    intro a _
    by_cases h : ∃ k, 0 < g k a
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, ite_eq_left hk]
      · have eq : gains U i k = g i (f i k) := by simp [gains,U]
        rw [eq]
        exact mul_le_mul_of_nonneg_right (high i k a hk) (Nat.cast_nonneg _)
      · intro j _ e
        rw [ite_eq_right (show ¬0 < g j a from fun hj => e (hg.single _ _ _ hj hk)),mul_zero]
      · simp
    push Not at h
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (h i) (Nat.cast_nonneg _))
    exact sum_nonneg fun k _ => by rw [ite_eq_right (not_lt.mpr (h k)),mul_zero]
  obtain ⟨L,hL,hs⟩ := refine_strict G U (fun k => (n k:ℝ)) nn (fun _ => Nat.cast_nonneg _)
    strict blocked
  exact ⟨L,n,hL,hs,cost⟩

#print axioms uniform_reduce
end Replication.GraphMargin
end

/- From GraphMargin.lean -/
/-!
# Exact continuous margin for arbitrary finite pair restrictions

The reciprocal of the best margin is the smallest total weight of
increasing paths. For each legal experiment one rival distribution
bounds all its probes by the same margin.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

universe u v
variable {I : Type u} [Fintype I] [Nonempty I]

/-- The graph itself is the only input. The winning word on the
attaining table is componentwise least on that table. -/
theorem graph_margin (G : Graph I) : ∃ f, Optimal.{u,v} G f :=
  optimum G (normal G)

/-- The same order works against every finite experiment. The
blocking distribution may depend on the experiment. -/
theorem graph_mixture (G : Graph I) :
    ∃ f, Optimal.{u,v} G f ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∃ w ∈ stdSimplex ℝ I, ∀ j, (∑ i, w i * g i j) ≤ 1 / weight G f := by
  obtain ⟨f,h⟩ := graph_margin.{u,v} G
  exact ⟨f,h,fun g hg => mixture g _ (h.upper g hg)⟩


/-- The positive scores in a row are constant. Different rows can
have different scales. Losses can still vary arbitrarily. -/
def Uniform {J : Type v} (g : I → J → ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c

omit [Fintype I] [Nonempty I] in
theorem uniform_gains (G : Graph I) (f : I → ℕ) [DecidableEq I] :
    Uniform (gains (ordered G f)) := by
  intro i
  refine ⟨1,one_pos,fun j h => ?_⟩
  by_cases e : i = j
  · subst j
    simp [gains,ordered]
  simp only [gains,ite_eq_right e,ordered] at h
  split at h <;> linarith [Nat.cast_nonneg (α := ℝ) (G.q i j)]

omit [Nonempty I] in
theorem delay_bound {G : Graph I} {f : I → ℕ} (hf : Cheapest G f)
    {J : Type v} [Fintype J] (g : I → J → ℝ) (hg : Legal G g) (hu : Uniform g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    (∑ i, paths G f i) ≤ ∑ j, w j := by
  choose c hc he using hu
  let a := fun i j => g i j / c i
  have pos (i j) : 0 < a i j ↔ 0 < g i j := div_pos_iff_of_pos_right (hc i)
  have one (i j) (p : 0 < a i j) : a i j = 1 := by
    unfold a
    rw [he i j ((pos i j).mp p), div_self (hc i).ne']
  have eq (i) (b : J → ℕ) :
      ∑ j, a i j * (b j:ℝ) = (∑ j, g i j * (b j:ℝ)) / c i := by
    simp only [a,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,sum_mul]
  have legal : Legal G a := by
    refine ⟨fun i j => ?_,fun i k j p r => hg.single _ _ _ ((pos i j).mp p)
      ((pos k j).mp r),?_⟩
    · rcases le_or_gt (a i j) 0 with h|h
      · exact h.trans zero_le_one
      · exact (one i j h).le
    intro i k e b hb
    rw [eq,eq]
    exact (hg.block i k e b hb).imp
      (fun h => div_nonpos_of_nonpos_of_nonneg h (hc i).le)
      (fun h => div_nonpos_of_nonpos_of_nonneg h (hc k).le)
  obtain ⟨L,n,hL,hn,le⟩ := uniform_reduce G a legal one w
    (fun i => by rw [eq]; exact div_pos (hw i) (hc i))
  obtain ⟨d,hd,hm,hp,hs⟩ := seed n hL hn
  obtain ⟨t,ht,bt⟩ := supplied_normal G L (fun i => (n i:ℝ)) d
    ⟨hL,hd,hm,hp⟩ (fun i => Nat.cast_nonneg _) hs
  have b : (∑ i, paths G t i) ≤ ∑ i, n i := by exact_mod_cast bt
  exact (hf.2 _ ht).trans (b.trans le)

open scoped Classical in
/-- One experiment attains the best possible margin over all legal
experiments and the earliest joint win over row-uniform experiments. -/
theorem graph_delay (G : Graph I) :
    ∃ f, Optimal.{u,v} G f ∧ Uniform (gains (ordered G f)) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → Uniform g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j:ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,h⟩ := graph_margin.{u,v} G
  exact ⟨f,h,uniform_gains G f,fun g hg hu => delay_bound h.cheapest g hg hu⟩

#print axioms graph_margin
#print axioms graph_mixture
#print axioms uniform_gains
#print axioms delay_bound
#print axioms graph_delay
end Replication.GraphMargin
end

/- From GraphExtrema.lean -/
/-!
# Three attained extrema for the same pair restrictions

The target t in the integer problem is specified before the experiment.
A strict positive total and a total of at least one are distinct conditions.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u
variable {I : Type u} [Fintype I] [Nonempty I]

/-- All guaranteed margins on finite legal tables. -/
def margins (G : Graph I) : Set ℝ :=
  {δ | ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ), Legal G g ∧
    ∃ p ∈ stdSimplex ℝ J, ∀ i, δ ≤ ∑ j, g i j * p j}

/-- Word lengths attaining an absolute target on every row. -/
def targetLengths (G : Graph I) (t : ℕ) : Set ℕ :=
  {n | ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) ∧ ∑ j, w j = n}

/-- Word lengths for strict wins under rowwise uniform positive gains. -/
def uniformLengths (G : Graph I) : Set ℕ :=
  {n | ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ Uniform g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ ∑ j, w j = n}

private theorem target_lower {G : Graph I} {f : I → ℕ} (opt : Optimal.{u,u} G f)
    {J : Type u} [Fintype J] (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (t : ℕ) (hw : ∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) :
    t * (∑ i, paths G f i) ≤ ∑ j, w j := by
  by_cases zero : (∑ j, w j) = 0
  · have z := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (w j))).mp zero
    obtain ⟨i⟩ := ‹Nonempty I›
    have ht : (t : ℝ) ≤ 0 := by simpa [fun j => z j (mem_univ j)] using hw i
    have he : t = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast ht)
    simp [he]
  let N : ℝ := ∑ j, (w j : ℝ)
  have pos : 0 < N := by unfold N; exact_mod_cast Nat.pos_of_ne_zero zero
  let p := fun j => (w j : ℝ) / N
  have div_sum (a : J → ℝ) : (∑ j, a j / N) = (∑ j, a j) / N := by
    simp only [div_eq_mul_inv, sum_mul]
  have hp : p ∈ stdSimplex ℝ J := by
    refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) pos.le, ?_⟩
    simp only [p, div_sum]
    exact div_self pos.ne'
  have h := opt.upper g hg p hp (t / N) (fun i => by
    simp only [p, ← mul_div_assoc, div_sum]
    exact div_le_div_of_nonneg_right (hw i) pos.le)
  have le := (div_le_div_iff₀ pos opt.positive).mp h
  rw [one_mul] at le
  unfold weight N at le
  exact_mod_cast le

/-- The same order gives the continuous optimum, the strict uniform
minimum and the absolute target minimum for every natural number t. -/
theorem graph_extrema (G : Graph I) :
    ∃ f : I → ℕ, Optimal.{u,u} G f ∧
      IsGreatest (margins G) (1 / weight G f) ∧
      IsLeast (uniformLengths G) (∑ i, paths G f i) ∧
      ∀ t : ℕ, IsLeast (targetLengths G t) (t * ∑ i, paths G f i) := by
  obtain ⟨f,opt⟩ := graph_margin.{u,u} G
  refine ⟨f,opt,⟨⟨I,inferInstance,_,opt.legal,_,opt.simplex,
    fun i => (opt.attains i).symm.le⟩,?_⟩,⟨⟨I,inferInstance,_,paths G f,opt.legal,
    uniform_gains G f,fun i => by rw [opt.word]; exact one_pos,rfl⟩,?_⟩,?_⟩
  · rintro δ ⟨J,inst,g,hg,p,hp,h⟩
    exact opt.upper g hg p hp δ h
  · rintro _ ⟨J,inst,g,w,hg,hu,hw,rfl⟩
    exact delay_bound opt.cheapest g hg hu w hw
  intro t
  refine ⟨⟨I,inferInstance,_,fun j => t * paths G f j,opt.legal,?_,(mul_sum univ _ t).symm⟩,?_⟩
  · intro i
    simp only [Nat.cast_mul,mul_left_comm _ (t : ℝ),← mul_sum,opt.word,mul_one,le_refl]
  · rintro _ ⟨J,inst,g,w,hg,hw,rfl⟩
    exact target_lower opt g hg w t hw

#print axioms graph_extrema
end Replication.GraphMargin
end

/- From SplitFlow.lean -/
/-!
# Directing activation charges and counting every continuation

Every charge at i from j is counted once for each edge directed out
of i other than the edge back to j, weighted by that outgoing edge.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

namespace SplitFlow
variable {I : Type*} [Fintype I] [DecidableEq I]

def rest (d : I → I → ℕ) (i j : I) := ∑ k ∈ univ.erase j, d i k

def Can (G : Graph I) (d : I → I → ℕ) (i j : I) : Prop :=
  1 + ∑ k, d i k ≤ d i j + d j i ∧
  G.q i j * (1 + ∑ k, d i k) ≤ (G.q i j + 1) * d i j + d j i

def Arrows (G : Graph I) (d : I → I → ℕ) (R : I → I → Prop) : Prop :=
  (∀ i j, R i j → 0 < G.q i j ∧ Can G d i j ∧ ¬ R j i) ∧
  (∀ i j, 0 < G.q i j → R i j ∨ R j i)

variable {G : Graph I} {d : I → I → ℕ} {R : I → I → Prop}

omit [DecidableEq I] in
theorem direct (G : Graph I) (d : I → I → ℕ)
    (edge : ∀ i j, 0 < G.q i j → Can G d i j ∨ Can G d j i) :
    ∃ R, Arrows G d R := by
  let e := Fintype.equivFin I
  let R := fun i j => 0 < G.q i j ∧ Can G d i j ∧ (¬ Can G d j i ∨ e i < e j)
  refine ⟨R,fun i j h => ⟨h.1,h.2.1,fun t => ?_⟩,fun i j h => ?_⟩
  · exact (h.2.2.resolve_left (not_not.mpr t.2.1)).not_ge
      (t.2.2.resolve_left (not_not.mpr h.2.1)).le
  have rev : 0 < G.q j i := by rwa [G.symm]
  rcases lt_trichotomy (e i) (e j) with lt|eq|gt
  · by_cases a : Can G d i j
    · exact Or.inl ⟨h,a,Or.inr lt⟩
    exact Or.inr ⟨rev,(edge i j h).resolve_left a,Or.inl a⟩
  · obtain rfl := e.injective eq
    rw [G.diag] at h
    omega
  · by_cases a : Can G d j i
    · exact Or.inr ⟨rev,a,Or.inr gt⟩
    exact Or.inl ⟨h,(edge i j h).resolve_right a,Or.inl a⟩

omit [DecidableEq I] in
theorem rank (h : Arrows G d R) : ∃ r : I → ℕ, ∀ i j, R i j → r i < r j := by
  classical
  let r := fun i => ∑ k, if R k i then d i k else 0
  refine ⟨r,fun i j a => ?_⟩
  obtain ⟨_,c,back⟩ := h.1 i j a
  have le : r i + d i j ≤ ∑ k, d i k := by
    unfold r
    rw [← sum_erase_add _ _ (mem_univ j), ite_eq_right back,add_zero]
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ j)]
    apply Nat.add_le_add_right
    exact sum_le_sum fun k _ => by split <;> simp
  have ge : d j i ≤ r j := by
    have t := single_le_sum (s := univ) (f := fun k => if R k j then d j k else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa only [ite_eq_left a] using t
  have := c.1
  omega

def weight (G : Graph I) (R : I → I → Prop) (i j : I) := if R i j then G.q i j else 0

private theorem charge (h : Arrows G d R) (i j : I) (a : R i j) :
    G.q i j + G.q i j * rest d i j ≤ d i j + d j i := by
  have t := (h.1 i j a).2.1.2
  rw [← add_sum_erase _ (d i) (mem_univ j)] at t
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at t
  unfold rest
  omega

theorem both (h : Arrows G d R) (i j : I) :
    G.q i j + (weight G R i j * rest d i j + weight G R j i * rest d j i)
      ≤ d i j + d j i := by
  by_cases a : R i j
  · simp only [weight,ite_eq_left a,ite_eq_right (h.1 i j a).2.2,zero_mul,add_zero]
    exact charge h i j a
  by_cases b : R j i
  · simp only [weight,ite_eq_right a,ite_eq_left b,zero_mul,zero_add,G.symm i j]
    rw [Nat.add_comm (d i j)]
    exact charge h j i b
  have z : G.q i j = 0 := Nat.eq_zero_of_not_pos fun p => (h.2 _ _ p).elim a b
  simp [weight,a,b,z]

private theorem swap (a d : I → I → ℕ) (i : I) :
    (∑ j, a i j * rest d i j) = ∑ j, d i j * rest a i j := by
  simp only [rest,← filter_ne',sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp [mul_ite,ne_comm,mul_comm]

omit [DecidableEq I] in
theorem doubleSum (x : I → I → ℕ) :
    (∑ i, ∑ j, (x i j + x j i)) = 2 * ∑ i, ∑ j, x i j := by
  simp only [sum_add_distrib,two_mul]
  rw [sum_comm (f := fun i j => x j i)]

theorem continuations (h : Arrows G d R) :
    (∑ i, ∑ j, G.q i j) + 2 * (∑ i, ∑ j, d i j * rest (weight G R) i j)
      ≤ 2 * ∑ i, ∑ j, d i j := by
  have t := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => both h i j
  rw [doubleSum d] at t
  have eq := doubleSum (fun i j => weight G R i j * rest d i j)
  simp only [sum_add_distrib] at t eq
  simp_rw [swap (weight G R) d] at eq t
  omega

#print axioms direct
#print axioms rank
#print axioms continuations
end SplitFlow
end Replication.GraphMargin
end

/- From SplitColor.lean -/
section
/-!
# A two-coloring of the forward edges

Work down from the highest rank. Color a vertex true exactly when it
has a false successor. A monochromatic edge then has two true endpoints,
each with a false successor outside the edge.
-/
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

private theorem successor_color (R : I → I → Prop) (r : I → ℕ)
    (hr : ∀ i j, R i j → r i < r j) :
    ∃ b : I → Bool, ∀ i, b i = true ↔ ∃ j, R i j ∧ b j = false := by
  classical
  let M := univ.sup r
  have layers (n : ℕ) : ∃ b : I → Bool, ∀ i, M < r i + n →
      (b i = true ↔ ∃ j, R i j ∧ b j = false) := by
    induction n with
    | zero =>
      refine ⟨fun _ => false, fun i h => ?_⟩
      have : r i ≤ M := le_sup (f := r) (mem_univ i)
      omega
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      let c := fun i => decide (∃ j, R i j ∧ b j = false)
      have rule (i : I) : c i = true ↔ ∃ j, R i j ∧ b j = false := by simp [c]
      have stable (i : I) (hi : M < r i + n) : c i = b i := by
        rw [Bool.eq_iff_iff, rule, hb i hi]
      refine ⟨c, fun i hi => ?_⟩
      rw [rule]
      refine exists_congr fun j => and_congr_right fun hij => ?_
      rw [stable j (by have := hr i j hij; omega)]
  obtain ⟨b,hb⟩ := layers (M+1)
  exact ⟨b, fun i => hb i (by omega)⟩

theorem branch_color (R : I → I → Prop) (r : I → ℕ) (hr : ∀ i j, R i j → r i < r j) :
    ∃ b : I → Bool, ∀ i j, R i j → b i = b j →
      (∃ k, k ≠ j ∧ R i k) ∧ (∃ k, k ≠ i ∧ R j k) := by
  obtain ⟨b,hb⟩ := successor_color R r hr
  refine ⟨b, fun i j hij he => ?_⟩
  have hj : b j = true := by
    cases e : b j with
    | false =>
      have hi := (hb i).mpr ⟨j,hij,e⟩
      simp [he,e] at hi
    | true => rfl
  have hi := he.trans hj
  obtain ⟨k,hik,hk⟩ := (hb i).mp hi
  obtain ⟨l,hjl,hl⟩ := (hb j).mp hj
  exact ⟨⟨k, by rintro rfl; simp [hk] at hj, hik⟩,
    ⟨l, by rintro rfl; simp [hl] at hi, hjl⟩⟩

#print axioms branch_color
end Replication.GraphMargin
end

/- From SplitCut.lean -/
/-!
# A weighted cut bound from the continuation count

A retained subgraph can omit inexpensive edges. The product bound on
penalties only tests continuations inside that subgraph.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

variable {I : Type*}

/-- The charge for each monochromatic edge must fit every two-edge
product through either endpoint within the chosen support. -/
structure CutPrices (G H : Graph I) (p : I → I → ℕ) : Prop where
  sub : ∀ i j, 0 < H.q i j → 0 < G.q i j
  symm : ∀ i j, p i j = p j i
  support : ∀ i j, 0 < p i j → 0 < H.q i j
  turn : ∀ i j k, j ≠ k → 0 < H.q i j → 0 < H.q i k → p i j ≤ G.q i j * G.q i k

namespace SplitFlow
variable [Fintype I] [DecidableEq I]
variable {G H : Graph I} {d p : I → I → ℕ} {R : I → I → Prop}

private theorem oneEnd (hp : CutPrices G H p)
    (i j : I) (e : 0 < H.q i j) (other : ∃ k, k ≠ j ∧ R i k ∧ 0 < H.q i k) :
    p i j ≤ G.q i j * rest (weight G R) i j := by
  obtain ⟨k,ne,ar,ek⟩ := other
  apply (hp.turn i j k ne.symm e ek).trans
  apply Nat.mul_le_mul_left
  have t := single_le_sum (f := weight G R i) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ k⟩)
  simpa! only [rest,weight,ite_eq_left ar] using t

omit [Fintype I] [DecidableEq I] in
private theorem share {p q a b u v : ℕ} (base : q ≤ a + b)
    (left : p ≤ q * u) (right : p ≤ q * v) : p ≤ a*u + b*v := by
  rcases le_total u v with h|h
  · exact left.trans ((Nat.mul_le_mul_right u base).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))
  exact right.trans ((Nat.mul_le_mul_right v base).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))

private theorem pointwise (h : Arrows G d R) (hp : CutPrices G H p) :
    ∃ b : I → Bool, ∀ i j, (if b i = b j then p i j else 0) ≤
      d i j * rest (weight G R) i j + d j i * rest (weight G R) j i := by
  obtain ⟨r,hr⟩ := rank h
  let A := fun i j => R i j ∧ 0 < H.q i j
  obtain ⟨b,hb⟩ := branch_color A r (fun i j a => hr i j a.1)
  let X := fun i j => d i j * rest (weight G R) i j
  have pay (i j : I) : (if b i = b j then p i j else 0) ≤ X i j + X j i := by
    by_cases eq : b i = b j
    · rw [ite_eq_left eq]
      by_cases pp : 0 < p i j
      · have e := hp.support i j pp
        have e' : 0 < H.q j i := by rwa [H.symm]
        have alt : (∃ k, k ≠ j ∧ A i k) ∧ (∃ k, k ≠ i ∧ A j k) := by
          rcases h.2 _ _ (hp.sub i j e) with f|f
          · exact hb i j ⟨f,e⟩ eq
          exact (hb j i ⟨f,e'⟩ eq.symm).symm
        have l := oneEnd (R := R) hp i j e alt.1
        have t := oneEnd (R := R) hp j i e' alt.2
        rw [hp.symm j i,G.symm j i] at t
        have base := (Nat.le_add_right _ _).trans (both h i j)
        exact share base l t
      omega
    simp [eq]
  exact ⟨b,pay⟩

/-- One budget works simultaneously for every subgraph and price vector. -/
theorem reserve (h : Arrows G d R) :
    ∃ Z : I → I → ℕ, (∑ i, ∑ j, G.q i j) + (∑ i, ∑ j, Z i j) ≤ 2 * ∑ i, ∑ j, d i j ∧
      ∀ (H : Graph I) (p : I → I → ℕ), CutPrices G H p →
      ∃ b : I → Bool, ∀ i j, (if b i = b j then p i j else 0) ≤ Z i j := by
  let X := fun i j => d i j * rest (weight G R) i j
  refine ⟨fun i j => X i j + X j i,?_,fun _ _ hp => pointwise h hp⟩
  rw [doubleSum X]
  exact continuations h

#print axioms reserve
end SplitFlow
end Replication.GraphMargin
end

/- From DelayTriangleStep.lean -/
/-!
# A weighted activation step on a pair of rows

As long as each row wins on the remaining positions, choose a subset
of size one above the edge weight. The opposite scores of that subset
pay for any prescribed sets of the respective sizes on the two rows.
-/
noncomputable section
namespace Replication.GraphMargin.Activation
open Finset

variable {W : Type*} [DecidableEq W]
variable {I J U V : Finset W} {x y : W → ℝ}

/-- The losses on V cover every choice of at most k gains on I. -/
def Pays (I : Finset W) (x : W → ℝ) (k : ℕ) (V : Finset W) : Prop :=
  ∀ S ⊆ I, S.card ≤ k → (∑ i ∈ S, x i) + (∑ i ∈ V, x i) ≤ 0

private def Top (I : Finset W) (x : W → ℝ) (U : Finset W) : Prop :=
  U ⊆ I ∧ ∀ S ⊆ I, S.card = U.card → (∑ i ∈ S, x i) ≤ ∑ i ∈ U, x i

private theorem Top.more (h : Top I x U) (hne : U ≠ I) :
    ∃ i ∈ I, i ∉ U ∧ Top I x (insert i U) := by
  have he : (I \ U).Nonempty := sdiff_nonempty.mpr (fun s => hne (Subset.antisymm h.1 s))
  obtain ⟨i,hi,m⟩ := exists_max_image _ x he
  obtain ⟨ii,iu⟩ := mem_sdiff.mp hi
  refine ⟨i,ii,iu,insert_subset ii h.1,?_⟩
  intro S hS hc
  rw [card_insert_of_notMem iu] at hc
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card (show U.card < S.card by omega)
  have cn := card_erase_of_mem hj
  have a := h.2 (S.erase j) ((erase_subset _ _).trans hS) (by omega)
  rw [sum_insert iu, ← add_sum_erase S x hj]
  exact add_le_add (m j (mem_sdiff.mpr ⟨hS hj,hj'⟩)) a

private theorem top_one (I : Finset W) (x : W → ℝ) (h : I.Nonempty) :
    ∃ U, Top I x U ∧ U.card = 1 := by
  have z : Top I x ∅ := by
    refine ⟨empty_subset _,fun S _ h => ?_⟩
    rw [card_empty] at h
    rw [card_eq_zero.mp h]
  obtain ⟨i,_,_,hi⟩ := z.more h.ne_empty.symm
  exact ⟨_,hi,by simp⟩

private theorem growStep (hx : 0 < (∑ i ∈ I, x i) + ∑ i ∈ J, x i)
    (hj : ∀ j ∈ J, x j ≤ 0) (ht : Top I x U) (hv : V ⊆ J)
    (paid : Pays I x (U.card-1) V) (hz : (∑ i ∈ U, x i) + ∑ i ∈ V, x i ≤ 0) :
    U ≠ I ∧ Pays I x U.card V := by
  constructor
  · rintro rfl
    have lo : (∑ i ∈ J \ V, x i) ≤ 0 := sum_nonpos fun i hi => hj i (mem_sdiff.mp hi).1
    linarith [sum_sdiff (f := x) hv]
  · intro S hs hc
    rcases hc.eq_or_lt with e|l
    · exact (add_le_add_left (ht.2 S hs e) _).trans hz
    · exact paid S hs (by omega)

private theorem extend {k : ℕ} (h : Pays I x k V) {i : W} (hi : i ∉ V)
    (neg : x i ≤ 0) : Pays I x k (insert i V) := by
  intro S hs hc
  rw [sum_insert hi]
  linarith [h S hs hc]

omit [DecidableEq W] in
private theorem start (h : ∀ j ∈ V, x j ≤ 0) : Pays I x 0 V := by
  intro S hs hc
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc),sum_empty,zero_add]
  exact sum_nonpos h

/-- Spend q+1 positions to make q activations. The charges are on the
same side as the positions counted by a or b. -/
theorem pair_step (I J : Finset W) (x y : W → ℝ) (q : ℕ) (hq : 0 < q)
    (hi : ∀ i ∈ I, y i ≤ 0) (hj : ∀ j ∈ J, x j ≤ 0)
    (hx : 0 < (∑ i ∈ I, x i) + ∑ i ∈ J, x i)
    (hy : 0 < (∑ j ∈ J, y j) + ∑ j ∈ I, y j)
    (block : ∀ U ⊆ I, ∀ V ⊆ J, U.card + V.card ≤ q+1 →
      (∑ i ∈ U, x i) + (∑ i ∈ V, x i) ≤ 0 ∨ (∑ i ∈ V, y i) + (∑ i ∈ U, y i) ≤ 0) :
    ∃ U ⊆ I, ∃ V ⊆ J, ∃ a b : ℕ, a+b = q ∧
      U.card ≤ q ∧ V.card ≤ q ∧ U.card ≤ a+1 ∧ V.card ≤ b+1 ∧
      Pays I x a V ∧ Pays J y b U := by
  have fill (r : ℕ) (hr : r < q) :
      ∃ U V : Finset W, Top I x U ∧ Top J y V ∧ 0 < U.card ∧ 0 < V.card ∧
        U.card + V.card = r+2 ∧ Pays I x (U.card-1) V ∧ Pays J y (V.card-1) U := by
    induction r with
    | zero =>
      have neI : I.Nonempty := by
        by_contra! e
        rw [e,sum_empty,zero_add] at hx
        exact hx.not_ge (sum_nonpos hj)
      have neJ : J.Nonempty := by
        by_contra! e
        rw [e,sum_empty,zero_add] at hy
        exact hy.not_ge (sum_nonpos hi)
      obtain ⟨U,hu,cu⟩ := top_one I x neI
      obtain ⟨V,hv,cv⟩ := top_one J y neJ
      exact ⟨U,V,hu,hv,by omega,by omega,by omega,
        by rw [cu]; exact start (fun j h => hj j (hv.1 h)),
        by rw [cv]; exact start (fun i h => hi i (hu.1 h))⟩
    | succ r ih =>
      obtain ⟨U,V,hu,hv,cu,cv,huv,pu,pv⟩ := ih (by omega)
      rcases block U hu.1 V hv.1 (by omega) with h|h
      · obtain ⟨ne,paid⟩ := growStep hx hj hu hv.1 pu h
        obtain ⟨i,hI,hU,ht⟩ := hu.more ne
        have c := card_insert_of_notMem hU
        exact ⟨_,V,ht,hv,by omega,cv,by omega,by simpa [c] using paid,extend pv hU (hi i hI)⟩
      · obtain ⟨ne,paid⟩ := growStep hy hi hv hu.1 pv h
        obtain ⟨j,hJ,hV,ht⟩ := hv.more ne
        have c := card_insert_of_notMem hV
        exact ⟨U,_,hu,ht,cu,by omega,by omega,extend pu hV (hj j hJ),by simpa [c] using paid⟩
  obtain ⟨U,V,hu,hv,cu,cv,huv,pu,pv⟩ := fill (q-1) (by omega)
  rcases block U hu.1 V hv.1 (by omega) with h|h
  · exact ⟨U,hu.1,V,hv.1,U.card,V.card-1,by omega,by omega,by omega,by omega,by omega,
      (growStep hx hj hu hv.1 pu h).2,pv⟩
  · exact ⟨U,hu.1,V,hv.1,U.card-1,V.card,by omega,by omega,by omega,by omega,by omega,
      pu,(growStep hy hi hv hu.1 pv h).2⟩

#print axioms pair_step
end Replication.GraphMargin.Activation
end

/- From DelayTriangleRow.lean -/
/-! # Paying for activations on one row -/
noncomputable section
namespace Replication.GraphMargin.Activation
open Finset
open scoped Classical

variable {I W : Type*} [Fintype I] [Fintype W]

def wins (g : I → W → ℝ) (i : I) := univ.filter (fun w => 0 < g i w)

/-- Row charges are paid from the opposite positions already used. -/
structure Row (g : I → W → ℝ) (i : I) (c : I → ℕ) (E : I → Finset W) : Prop where
  diag : c i = 0
  empty : E i = ∅
  sub : ∀ j, E j ⊆ wins g j
  pay : ∀ S ⊆ wins g i, S.card ≤ ∑ j, c j →
    (∑ w ∈ S, g i w) + (∑ j, ∑ w ∈ E j, g i w) ≤ 0

variable {g : I → W → ℝ} {i j : I} {c : I → ℕ} {E : I → Finset W}

omit [Fintype I] in
theorem wins_mem {w : W} : w ∈ wins g i ↔ 0 < g i w := by simp [wins]

theorem partition (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) :
    ∑ i, (wins g i).card ≤ Fintype.card W := by
  simp only [wins, card_eq_sum_ones, sum_filter]
  rw [sum_comm, ← card_univ, card_eq_sum_ones]
  apply sum_le_sum
  intro w _
  by_cases h : ∃ i, 0 < g i w
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i, ite_eq_left hi]
    · intro k _ hk
      exact ite_eq_right fun h => hk (single _ _ _ h hi)
    · simp
  · push Not at h
    simp [not_lt.mpr (h _)]

private theorem total (win : 0 < ∑ w, g i w)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k)
    (ls : ∀ k, E k ⊆ wins g k) (z : E i = ∅) :
    0 < (∑ w ∈ wins g i, g i w) + ∑ k, ∑ w ∈ E k, g i w := by
  classical
  have eq (k) : (∑ w ∈ E k, g i w) = ∑ w, if w ∈ E k then g i w else 0 := by
    rw [← sum_filter,show univ.filter (fun w => w ∈ E k) = E k by ext; simp]
  apply win.trans_le
  simp only [wins,sum_filter,eq]
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases h : ∃ k, w ∈ E k
  · obtain ⟨k,hk⟩ := h
    have neg : g i w ≤ 0 := le_of_not_gt fun u => by
      have e := single i k w u (wins_mem.mp (ls k hk))
      rw [← e,z] at hk
      simp at hk
    rw [sum_eq_single k,ite_eq_left hk,ite_eq_right (not_lt.mpr neg),zero_add]
    · intro l _ hl
      exact ite_eq_right fun h => hl (single l k w (wins_mem.mp (ls l h)) (wins_mem.mp (ls k hk)))
    · simp
  · push Not at h
    simp only [ite_eq_right (h _),sum_const_zero,add_zero]
    split <;> simp_all only [le_refl,not_lt]

theorem Row.room (r : Row g i c E) (win : 0 < ∑ w, g i w)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) :
    1 + (∑ k, c k) ≤ (wins g i).card := by
  by_contra! h
  exact (total win single r.sub r.empty).not_ge (r.pay _ (Subset.refl _) (by omega))

theorem Row.initial (g : I → W → ℝ) (i : I) :
    Row g i (fun _ => 0) (fun _ => ∅) := by
  refine ⟨rfl,rfl,fun _ => empty_subset _,fun S _ h => ?_⟩
  have e : S = ∅ := card_eq_zero.mp (by simpa using h)
  simp [e]

variable [DecidableEq I] [DecidableEq W]

theorem Row.free (r : Row g i c E) (win : 0 < ∑ w, g i w)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) {T : Finset W}
    (sub : T ⊆ wins g i) (num : T.card ≤ ∑ k, c k) (ne : i ≠ j) :
    0 < (∑ w ∈ wins g i \ T, g i w) + ∑ w ∈ wins g j \ E j, g i w := by
  let L := fun k => if k = j then wins g j else E k
  have ls (k) : L k ⊆ wins g k := by
    by_cases h : k = j
    · subst k; simp [L]
    · simpa [L,h] using r.sub k
  have z : L i = ∅ := by simp [L,ne,r.empty]
  have pos := total win single ls z
  have split : (∑ k, ∑ w ∈ L k, g i w) =
      (∑ k, ∑ w ∈ E k, g i w) + ∑ w ∈ wins g j \ E j, g i w := by
    rw [← add_sum_erase _ (fun k => ∑ w ∈ L k, g i w) (mem_univ j),
      ← add_sum_erase _ (fun k => ∑ w ∈ E k, g i w) (mem_univ j)]
    have eq : (∑ k ∈ univ.erase j, ∑ w ∈ L k, g i w) =
        ∑ k ∈ univ.erase j, ∑ w ∈ E k, g i w :=
      sum_congr rfl fun k h => by simp only [L, ite_eq_right (mem_erase.mp h).1]
    rw [eq,show L j = wins g j by simp [L]]
    linarith [sum_sdiff (f := g i) (r.sub j)]
  linarith [sum_sdiff (f := g i) sub,r.pay T sub num]

omit [DecidableEq W] in
theorem sum_update (j : I) (c : I → ℕ) (a : ℕ) :
    ∑ k, Function.update c j (c j + a) k = (∑ k, c k) + a := by
  rw [← add_sum_erase _ (Function.update c j (c j + a)) (mem_univ j),
    ← add_sum_erase _ c (mem_univ j),Function.update_self]
  have eq : ∑ k ∈ univ.erase j, Function.update c j (c j + a) k =
      ∑ k ∈ univ.erase j, c k :=
    sum_congr rfl fun k h => Function.update_of_ne (mem_erase.mp h).1 _ _
  rw [eq]; omega

theorem Row.add (r : Row g i c E) (ne : i ≠ j)
    {T V : Finset W} {a : ℕ} (num : T.card ≤ ∑ k, c k) (hv : V ⊆ wins g j \ E j)
    (pay : Pays (wins g i \ T) (g i) a V) :
    Row g i (Function.update c j (c j + a)) (Function.update E j (E j ∪ V)) := by
  have dis : Disjoint (E j) V := disjoint_left.mpr fun w h m => (mem_sdiff.mp (hv m)).2 h
  refine ⟨by simp [ne,r.diag],by simp [ne,r.empty],?_,?_⟩
  · intro k
    by_cases h : k = j
    · subst k
      simp only [Function.update_self]
      exact union_subset (r.sub j) (hv.trans sdiff_subset)
    · simpa [h] using r.sub k
  intro S hs hc
  rw [sum_update] at hc
  have losses : (∑ k, ∑ w ∈ Function.update E j (E j ∪ V) k, g i w) =
      (∑ k, ∑ w ∈ E k, g i w) + ∑ w ∈ V, g i w := by
    rw [← add_sum_erase _ (fun k => ∑ w ∈ Function.update E j (E j ∪ V) k, g i w) (mem_univ j),
      ← add_sum_erase _ (fun k => ∑ w ∈ E k, g i w) (mem_univ j)]
    have eq : (∑ k ∈ univ.erase j, ∑ w ∈ Function.update E j (E j ∪ V) k, g i w) =
        ∑ k ∈ univ.erase j, ∑ w ∈ E k, g i w :=
      sum_congr rfl fun k h => by rw [Function.update_of_ne (mem_erase.mp h).1]
    rw [eq, Function.update_self, sum_union dis]; linarith
  have le : S.card - (∑ k, c k) ≤ (S \ T).card := by
    have h := card_sdiff_add_card_inter S T
    have b : (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
    omega
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq le
  have sub : A ⊆ S := ha.trans sdiff_subset
  have n : (S \ A).card ≤ ∑ k, c k := by rw [card_sdiff_of_subset sub]; omega
  have p := pay A (ha.trans (sdiff_subset_sdiff hs (Subset.refl T))) (by omega)
  rw [losses]
  linarith [r.pay _ (sdiff_subset.trans hs) n,sum_sdiff (f := g i) sub]

#print axioms Row.free
#print axioms Row.room
#print axioms Row.add
end Replication.GraphMargin.Activation
end

/- From DelayTriangleActive.lean -/
/-!
# Simultaneous activation for arbitrary weighted graphs

An edge with two spare positions admits another step. At a state
maximizing the total charges one endpoint of every edge is exhausted.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
variable {I W : Type*} [Fintype I] [Fintype W]

namespace Activation

private structure State (q : I → I → ℕ) (g : I → W → ℝ) (c : I → I → ℕ)
    (E : I → I → Finset W) : Prop where
  row : ∀ i, Row g i (c i) (E i)
  edge : ∀ i j, (E j i).card ≤ c i j + c j i ∧
    q i j * (E j i).card ≤ (q i j + 1) * c i j + c j i

private theorem maximal (q : I → I → ℕ) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w) :
    ∃ c E, State q g c E ∧
      ∀ d F, State q g d F → (∑ i, ∑ j, d i j) ≤ ∑ i, ∑ j, c i j := by
  classical
  let f := (range (Fintype.card W + 1)).filter (fun n =>
    ∃ c E, State q g c E ∧ (∑ i, ∑ j, c i j) = n)
  have he : f.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun _ _ => 0, fun _ _ => ∅, ⟨Row.initial g,by simp⟩,by simp⟩⟩
  obtain ⟨n,hn,m⟩ := exists_max_image f id he
  obtain ⟨c,E,h,rfl⟩ := (mem_filter.mp hn).2
  refine ⟨c,E,h,fun d F hd => ?_⟩
  apply m (∑ i, ∑ j, d i j)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),d,F,hd,rfl⟩
  apply le_trans _ (partition single)
  exact sum_le_sum fun i _ => (Nat.le_add_left _ _).trans ((hd.row i).room (win i) single)

private theorem charge {a b u q r c d : ℕ}
    (edge : r ≤ c+d ∧ q*r ≤ (q+1)*c+d) (cost : a+b = q) (hu : u ≤ q) (cu : u ≤ a+1) :
    r+u ≤ c+a+(d+b) ∧ q*(r+u) ≤ (q+1)*(c+a)+(d+b) := by
  have mul := Nat.mul_le_mul_left q cu
  simp only [Nat.mul_add, Nat.mul_one,Nat.add_mul, Nat.one_mul] at *
  omega

private theorem grow {q : I → I → ℕ} {g : I → W → ℝ} {c : I → I → ℕ}
    {E : I → I → Finset W} {i j : I}
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k)
    (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0)
    (symm : ∀ i j, q i j = q j i) (h : State q g c E)
    (ne : i ≠ j) (hq : 0 < q i j) (mi : (E j i).card ≤ ∑ k, c i k)
    (mj : (E i j).card ≤ ∑ k, c j k) :
    ∃ d F, State q g d F ∧ (∑ i, ∑ j, c i j) < ∑ i, ∑ j, d i j := by
  classical
  have neg {i j : I} (ne : i ≠ j) (w : W) (hw : w ∈ wins g i \ E j i) : g j w ≤ 0 :=
    le_of_not_gt fun a => ne (single i j w (wins_mem.mp (mem_sdiff.mp hw).1) a)
  have block' (U : Finset W) (hu : U ⊆ wins g i \ E j i)
      (V : Finset W) (hv : V ⊆ wins g j \ E i j) (l : U.card + V.card ≤ q i j+1) :
      (∑ w ∈ U, g i w) + (∑ w ∈ V, g i w) ≤ 0 ∨
      (∑ w ∈ V, g j w) + (∑ w ∈ U, g j w) ≤ 0 := by
    have dis : Disjoint U V := disjoint_left.mpr fun w hx hy =>
      (neg ne _ (hu hx)).not_gt (wins_mem.mp (mem_sdiff.mp (hv hy)).1)
    have z := block i j ne (U ∪ V) ((card_union_le _ _).trans l)
    rw [sum_union dis,sum_union dis,add_comm (∑ w ∈ U, g j w)] at z
    exact z
  obtain ⟨U,hu,V,hv,a,b,ab,lu,lv,cu,cv,pu,pv⟩ :=
    pair_step _ _ _ _ _ hq (neg ne) (neg ne.symm)
      ((h.row i).free (win i) single ((h.row j).sub i) mi ne)
      ((h.row j).free (win j) single ((h.row i).sub j) mj ne.symm) block'
  let d := fun k l => if k = i ∧ l = j then c i j + a else
    if k = j ∧ l = i then c j i + b else c k l
  let F := fun k l => if k = i ∧ l = j then E i j ∪ V else
    if k = j ∧ l = i then E j i ∪ U else E k l
  have dj : Disjoint (E i j) V :=
    disjoint_left.mpr fun w hw m => (mem_sdiff.mp (hv m)).2 hw
  have di : Disjoint (E j i) U :=
    disjoint_left.mpr fun w hw m => (mem_sdiff.mp (hu m)).2 hw
  have valid : State q g d F := by
    constructor
    · intro k
      by_cases e : k = i
      · subst k
        have dc : d i = Function.update (c i) j (c i j + a) := by
          ext l; by_cases el : l = j
          · subst l; simp [d]
          · simp [d,ne,el]
        have ef : F i = Function.update (E i) j (E i j ∪ V) := by
          funext l; by_cases el : l = j
          · subst l; simp [F]
          · simp [F,ne,el]
        rw [dc,ef]
        exact (h.row i).add ne mi hv pu
      by_cases t : k = j
      · subst k
        have dc : d j = Function.update (c j) i (c j i + b) := by
          ext l; by_cases el : l = i
          · subst l; simp [d,ne.symm]
          · simp [d,ne.symm,el]
        have ef : F j = Function.update (E j) i (E j i ∪ U) := by
          funext l; by_cases el : l = i
          · subst l; simp [F,ne.symm]
          · simp [F,ne.symm,el]
        rw [dc,ef]
        exact (h.row j).add ne.symm mj hu pv
      simpa [d,F,e,t] using h.row k
    · intro k l
      by_cases e : k = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := e
        simp only [F,d,ne,ne.symm,and_self,ite_true,
          ite_false,card_union_of_disjoint di]
        exact charge (h.edge _ _) ab lu cu
      by_cases t : k = j ∧ l = i
      · obtain ⟨rfl,rfl⟩ := t
        simp only [F,d,ne,ne.symm,and_self,ite_true,
          ite_false,card_union_of_disjoint dj]
        exact charge (h.edge _ _) (by rw [add_comm b,ab,symm]) (by rwa [symm]) cv
      have e' : ¬(l = j ∧ k = i) := fun a => e a.symm
      have t' : ¬(l = i ∧ k = j) := fun a => t a.symm
      simpa only [d,F,ite_eq_right e,ite_eq_right t,ite_eq_right e',ite_eq_right t'] using h.edge k l
  have inc (k l) : c k l ≤ d k l := by
    unfold d
    split_ifs with h1 h2
    · obtain ⟨rfl,rfl⟩ := h1
      omega
    · obtain ⟨rfl,rfl⟩ := h2
      omega
    · exact le_rfl
  refine ⟨d,F,valid,sum_lt_sum (fun k _ => sum_le_sum fun l _ => inc k l) ?_⟩
  by_cases ha : 0 < a
  · exact ⟨i,mem_univ _,sum_lt_sum (fun l _ => inc i l) ⟨j,mem_univ _,by simp [d,ha]⟩⟩
  · have hb : 0 < b := by omega
    exact ⟨j,mem_univ _,sum_lt_sum (fun l _ => inc j l) ⟨i,mem_univ _,by simp [d,ne.symm,hb]⟩⟩

end Activation

open Activation

/-- Simultaneous edge bounds with each row's actual position budget. -/
theorem activation_rows (q : I → I → ℕ) (diag : ∀ i, q i i = 0)
    (symm : ∀ i j, q i j = q j i) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0) :
    ∃ c : I → I → ℕ, (∀ i, c i i = 0) ∧
      (∀ i, 1 + (∑ j, c i j) ≤ (univ.filter fun w => 0 < g i w).card) ∧
      ∀ i j, 0 < q i j →
        (1 + (∑ k, c i k) ≤ c i j + c j i ∧
          q i j * (1 + ∑ k, c i k) ≤ (q i j + 1) * c i j + c j i) ∨
        (1 + (∑ k, c j k) ≤ c j i + c i j ∧
          q i j * (1 + ∑ k, c j k) ≤ (q i j + 1) * c j i + c i j) := by
  obtain ⟨c,E,h,maximality⟩ := maximal q g single win
  refine ⟨c,fun i => (h.row i).diag,fun i => (h.row i).room (win i) single,?_⟩
  intro i j hq
  have ne : i ≠ j := by rintro rfl; rw [diag] at hq; omega
  by_cases mi : (E j i).card ≤ ∑ k, c i k
  · by_cases mj : (E i j).card ≤ ∑ k, c j k
    · obtain ⟨d,F,valid,lt⟩ := grow single win block symm h ne hq mi mj
      exact (lt.not_ge (maximality d F valid)).elim
    · right
      rw [symm i j]
      have le : 1 + (∑ k, c j k) ≤ (E i j).card := by omega
      exact ⟨le.trans (h.edge j i).1,(Nat.mul_le_mul_left _ le).trans (h.edge j i).2⟩
  · left
    have le : 1 + (∑ k, c i k) ≤ (E j i).card := by omega
    exact ⟨le.trans (h.edge i j).1,(Nat.mul_le_mul_left _ le).trans (h.edge i j).2⟩

/-- Summed form of the weighted activation certificate. -/
theorem activation (q : I → I → ℕ) (diag : ∀ i, q i i = 0)
    (symm : ∀ i j, q i j = q j i) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0) :
    ∃ c : I → I → ℕ, (∀ i, c i i = 0) ∧
      (∑ i, (1 + ∑ j, c i j)) ≤ Fintype.card W ∧
      ∀ i j, 0 < q i j →
        (1 + (∑ k, c i k) ≤ c i j + c j i ∧
          q i j * (1 + ∑ k, c i k) ≤ (q i j + 1) * c i j + c j i) ∨
        (1 + (∑ k, c j k) ≤ c j i + c i j ∧
          q i j * (1 + ∑ k, c j k) ≤ (q i j + 1) * c j i + c i j) := by
  obtain ⟨c,e,b,r⟩ := activation_rows q diag symm g single win block
  exact ⟨c,e,(sum_le_sum (fun i _ => b i)).trans (partition single),r⟩

#print axioms activation_rows
#print axioms activation
end Replication.GraphMargin
end

/- From DelayPositions.lean -/
/-!
# Expanding a word into positions

Retain the entire legal table on the copies. In particular the block
condition still tests arbitrary repetitions of a single position.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem positions {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    Legal G (fun i (a : Σ j, Fin (w j)) => g i a.1) ∧
    (∀ i, 0 < ∑ a : (Σ j, Fin (w j)), g i a.1) ∧
    Fintype.card (Σ j, Fin (w j)) = ∑ j, w j := by
  refine ⟨⟨fun i a => hg.cap i a.1, fun i k a => hg.single i k a.1, ?_⟩, ?_, ?_⟩
  · intro i k e p hp
    rw [Fintype.sum_sigma] at hp
    simpa only [Fintype.sum_sigma,Nat.cast_sum,mul_sum] using
      hg.block i k e (fun j => ∑ a : Fin (w j), p ⟨j,a⟩) hp
  · intro i
    simpa [Fintype.sum_sigma,mul_comm] using hw i
  · simp [Fintype.card_sigma]

#print axioms positions
end Replication.GraphMargin
end

/- From DelayPrefixCap.lean -/
/-!
# Truncating at the last paid position

Remove a largest gain and charge it against the budget. Repeating
this argument produces a positive cap without ordering the positions
or imposing any condition on equal gains.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem prefix_cap {J : Type*} [DecidableEq J] (g : J → ℝ)
    (W : Finset J) (k : ℕ) (D : ℝ) (hk : 0 < k)
    (large : D < ∑ j ∈ W, g j)
    (small : ∀ V ⊆ W, V.card < k → ∑ j ∈ V, g j ≤ D) :
    ∃ c : ℝ, 0 < c ∧ (∃ j ∈ W, g j = c) ∧
      (k:ℝ)-1 < ∑ j ∈ W, min 1 (g j / c) := by
  induction k generalizing W D with
  | zero => omega
  | succ k ih =>
    have hD : 0 ≤ D := by simpa using small ∅ (empty_subset _) (by simp)
    have hw : W.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at large
      exact hD.not_gt large
    obtain ⟨j,hj,mj⟩ := exists_max_image W g hw
    have hp : 0 < g j := by
      by_contra! h
      exact (hD.trans_lt large).not_ge (sum_nonpos fun v hv => (mj v hv).trans h)
    by_cases z : k = 0
    · subst k
      refine ⟨g j,hp,⟨j,hj,rfl⟩,?_⟩
      have eq : (∑ v ∈ W, min 1 (g v / g j)) = (∑ v ∈ W, g v) / g j := by
        simp only [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro v hv
        rw [← div_eq_mul_inv]
        exact min_eq_right ((div_le_one hp).mpr (mj v hv))
      rw [eq]
      simpa using div_pos (hD.trans_lt large) hp
    have l : D - g j < ∑ v ∈ W.erase j, g v := by
      rw [← add_sum_erase _ g hj] at large
      linarith
    have s (V : Finset J) (sub : V ⊆ W.erase j) (card : V.card < k) :
        ∑ v ∈ V, g v ≤ D - g j := by
      have out : j ∉ V := fun h => notMem_erase _ _ (sub h)
      have b := small (insert j V) (insert_subset hj (sub.trans (erase_subset _ _)))
        (by rw [card_insert_of_notMem out]; omega)
      rw [sum_insert out] at b
      linarith
    obtain ⟨c,hc,⟨v,hv,ev⟩,bc⟩ := ih _ _ (Nat.pos_of_ne_zero z) l s
    have hv' := (mem_erase.mp hv).2
    refine ⟨c,hc,⟨v,hv',ev⟩,?_⟩
    have hle : c ≤ g j := ev ▸ mj v hv'
    rw [← add_sum_erase _ _ hj,min_eq_left ((one_le_div hc).mpr hle)]
    push_cast
    linarith

#print axioms prefix_cap
end Replication.GraphMargin
end

/- From DelayRace.lean -/
/-!
# Integer delay from a two-row selection argument

Choose a largest subset with both scores at most one and with at most
`m` positions from the first row and `n` from the second. A nonpositive
score forces the corresponding position limit to be attained, since one
more position of that row could otherwise be added. Deleting the subset
preserves the strict threshold for that row and costs at most one unit of
the other threshold. This gives a descent on the sum of thresholds.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

namespace DelayRace
variable {ι : Type*} [DecidableEq ι]
variable {I J S : Finset ι} {x y : ι → ℝ} {A B m n : ℕ}

private def Fits (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) (S : Finset ι) : Prop :=
  S ⊆ I ∪ J ∧ (I ∩ S).card ≤ m ∧ (J ∩ S).card ≤ n ∧
    (∑ i ∈ S, x i) ≤ 1 ∧ (∑ i ∈ S, y i) ≤ 1

private theorem Fits.swap (h : Fits I J x y m n S) : Fits J I y x n m S :=
  ⟨by rw [union_comm]; exact h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

private theorem largest (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) :
    ∃ S, Fits I J x y m n S ∧ ∀ T, Fits I J x y m n T → T.card ≤ S.card := by
  classical
  let F := (I ∪ J).powerset.filter (Fits I J x y m n)
  have h : F.Nonempty := ⟨∅, by simp [F, Fits]⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image F card h
  exact ⟨S,(mem_filter.mp hS).2,fun T hT =>
    maxS T (mem_filter.mpr ⟨mem_powerset.mpr hT.1,hT⟩)⟩

private theorem leftover (hd : Disjoint I J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0) (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i)
    (hs : S ⊆ I ∪ J) (hz : (∑ i ∈ S, x i) ≤ 0) : A ≤ (I \ S).card := by
  have eq := sum_sdiff (f := x) hs
  rw [union_sdiff_distrib, sum_union (hd.mono sdiff_subset sdiff_subset)] at eq
  have lo : (∑ i ∈ J \ S, x i) ≤ 0 :=
    sum_nonpos fun i hi => (hj i (mem_sdiff.mp hi).1).2
  have up : (∑ i ∈ I \ S, x i) ≤ ((I \ S).card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ I \ S, (1:ℝ) := sum_le_sum fun i h => (hi i (mem_sdiff.mp h).1).1
      _ = _ := by simp
  have lt : (A:ℝ) < ((I \ S).card:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

private theorem saturated (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hI : I.card < A + m*B)
    (hs : Fits I J x y m n S) (maxS : ∀ T, Fits I J x y m n T → T.card ≤ S.card)
    (hz : (∑ i ∈ S, x i) ≤ 0) :
    0 < B-1 ∧ (I \ S).card < A + m*(B-1) ∧ (I ∩ S).card = m := by
  obtain ⟨sub,ci,cj,_,sy⟩ := hs
  have low := leftover hd hi hj hx sub hz
  have full : (I ∩ S).card = m := by
    by_contra ne
    obtain ⟨i,hi'⟩ := card_pos.mp (hA.trans_le low)
    obtain ⟨hI',hS'⟩ := mem_sdiff.mp hi'
    have hJ' := disjoint_left.mp hd hI'
    obtain ⟨cap,neg⟩ := hi i hI'
    have add : Fits I J x y m n (insert i S) := by
      refine ⟨insert_subset (mem_union_left _ hI') sub, ?_, ?_, ?_, ?_⟩
      · rw [inter_insert_of_mem hI', card_insert_of_notMem (by simp [hS'])]
        omega
      · rwa [inter_insert_of_notMem hJ']
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_right hz).trans cap
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_left neg).trans sy
    have bad := maxS _ add
    rw [card_insert_of_notMem hS'] at bad
    omega
  have size := card_sdiff_add_card_inter I S
  have mul : m*B = m*(B-1) + m := by
    rw [← Nat.mul_succ, show (B-1).succ = B by omega]
  have shrink : (I \ S).card < A + m*(B-1) := by omega
  refine ⟨?_,shrink,full⟩
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e, mul_zero, add_zero] at shrink
  exact shrink.not_ge low

private theorem used (hs : S ⊆ I ∪ J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hn : 0 < n) (sat : (∑ i ∈ S, y i) ≤ 0 → (J ∩ S).card = n) :
    (J \ S).card < J.card := by
  have size := card_sdiff_add_card_inter J S
  by_contra! e
  have z : (J ∩ S).card = 0 := by omega
  have low : (∑ i ∈ S, y i) ≤ 0 := by
    apply sum_nonpos
    intro i h
    rcases mem_union.mp (hs h) with h'|h'
    · exact (hi i h').2
    · exact ((card_pos.mpr ⟨i,mem_inter.mpr ⟨h',h⟩⟩).ne' z).elim
  exact hn.ne (z.symm.trans (sat low))

private theorem descent (fuel : ℕ) (h : A+B ≤ fuel) (hA : 0 < A) (hB : 0 < B)
    (hm : 0 < m) (hn : 0 < n) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (hI : I.card < A + m*B) (hJ : J.card < B + n*A)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ m+n → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    False := by
  induction fuel generalizing I J A B with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨S,hs,maxS⟩ := largest I J x y m n
    have satX := saturated hA hB hd hi hj hx hI hs maxS
    have satY := saturated hB hA hd.symm hj hi (by rwa [union_comm]) hJ hs.swap
      (fun T h => maxS T h.swap)
    obtain ⟨sub,ci,cj,sx,sy⟩ := hs
    have size : S.card ≤ m+n := by
      have eq : S = (I ∩ S) ∪ (J ∩ S) := by
        ext i
        simp only [mem_union,mem_inter]
        exact ⟨fun h => (mem_union.mp (sub h)).imp (fun a => ⟨a,h⟩) (fun a => ⟨a,h⟩),
          fun h => h.elim And.right And.right⟩
      exact (congrArg card eq).le.trans ((card_union_le _ _).trans (Nat.add_le_add ci cj))
    have eqX := sum_sdiff (f := x) sub
    have eqY := sum_sdiff (f := y) sub
    rw [union_sdiff_distrib] at eqX eqY
    have hd' : Disjoint (I \ S) (J \ S) := hd.mono sdiff_subset sdiff_subset
    have hi' : ∀ i ∈ I \ S, x i ≤ 1 ∧ y i ≤ 0 := fun i h => hi i (mem_sdiff.mp h).1
    have hj' : ∀ j ∈ J \ S, y j ≤ 1 ∧ x j ≤ 0 := fun j h => hj j (mem_sdiff.mp h).1
    have block' (T : Finset ι) (ht : T ⊆ (I \ S) ∪ (J \ S)) :=
      block T (ht.trans (union_subset_union sdiff_subset sdiff_subset))
    rcases block S sub size with hz|hz
    · obtain ⟨pos,shrink,_⟩ := satX hz
      have other := used sub hi hn (fun e => (satY e).2.2)
      refine ih (A := A) (B := B-1) (by omega) hA pos hd' hi' hj' ?_ ?_ shrink
        (by omega) block'
      · linarith
      · rw [Nat.cast_sub hB, Nat.cast_one]
        linarith
    · obtain ⟨pos,shrink,_⟩ := satY hz
      have other := used (I := J) (J := I) (S := S) (by rwa [union_comm]) hj hm
        (fun e => (satX e).2.2)
      refine ih (A := A-1) (B := B) (by omega) pos hB hd' hi' hj' ?_ ?_ (by omega)
        shrink block'
      · rw [Nat.cast_sub hA, Nat.cast_one]
        linarith
      · linarith

end DelayRace

/-- An integer obstruction for two disjoint sets of positions. The two
quotients use opposite thresholds and are rounded down separately. -/
theorem delay_race {ι : Type*} [DecidableEq ι] (I J : Finset ι) (x y : ι → ℝ)
    (A B q : ℕ) (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ q+1 → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    q ≤ (I.card-A)/B + (J.card-B)/A := by
  by_contra! bad
  let m := (I.card-A)/B + 1
  let n := (J.card-B)/A + 1
  have hI : I.card-A < m*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have hJ : J.card-B < n*A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  exact DelayRace.descent (A+B) le_rfl hA hB (m := m) (n := n)
    (Nat.succ_pos _) (Nat.succ_pos _) hd hi hj hx hy (by omega) (by omega)
    (fun S hs h => block S hs (by unfold m n at h; omega))

#print axioms delay_race
end Replication.GraphMargin
end

/- From DelayPrefix.lean -/
/-!
# Response lengths against sets of opponents

For each set of opponents, choose as few positions as possible to beat
the losses from all their positive positions. For an added opponent,
the two resulting choices together still beat the previous losses on
both rows. Capping and rescaling turns those losses into integer
thresholds for the two-row selection argument.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem prefix_nonpos {J : Type*} (g : J → ℝ) (c : ℝ) (hc : 0 < c)
    (V : Finset J) (h : (∑ w ∈ V, g w) ≤ 0) :
    (∑ w ∈ V, min 1 (g w / c)) ≤ 0 := by
  calc
    _ ≤ ∑ w ∈ V, g w / c := sum_le_sum fun _ _ => min_le_right _ _
    _ = (∑ w ∈ V, g w) / c := by simp only [div_eq_mul_inv,sum_mul]
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hc.le

variable {I J : Type*} [Fintype J]

theorem prefix_block (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (i k : I) (e : i ≠ k) (V : Finset J) (h : V.card ≤ G.q i k + 1) :
    (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0 := by
  classical
  let v := fun w => if w ∈ V then 1 else (0:ℕ)
  have he : univ.filter (fun w => w ∈ V) = V := by ext; simp
  have hc : (∑ w, v w) = V.card := by
    unfold v
    rw [← sum_filter,he]
    simp
  have ht (r : I) : (∑ w, g r w * (v w:ℝ)) = ∑ w ∈ V, g r w := by
    simp only [v,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,he]
  simpa only [ht] using hg.block i k e v (hc.trans_le h)

variable [Fintype I] [DecidableEq I]

theorem prefix_rows (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ, (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      (∑ i, (univ.filter fun w => 0 < g i w).card) ≤ Fintype.card J ∧
      (∀ i, F i univ ≤ (univ.filter fun w => 0 < g i w).card) ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  classical
  let P := fun i => univ.filter fun w => 0 < g i w
  have hp {i w} : w ∈ P i ↔ 0 < g i w := by simp [P]
  have partition : ∑ i, (P i).card ≤ Fintype.card J := by
    simp only [card_eq_sum_ones, P, sum_filter]
    rw [sum_comm, ← card_univ, card_eq_sum_ones]
    apply sum_le_sum
    intro w _
    by_cases h : ∃ i, 0 < g i w
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i, ite_eq_left hi]
      · intro k _ hk
        exact ite_eq_right fun h => hk (hg.single _ _ _ h hi)
      · simp
    · push Not at h
      simp [not_lt.mpr (h _)]
  let loss := fun i k => if i = k then 0 else -(∑ w ∈ P k, g i w)
  have neg {i k : I} (e : i ≠ k) {w : J} (h : w ∈ P k) : g i w ≤ 0 :=
    le_of_not_gt fun u => e (hg.single _ _ _ u (hp.mp h))
  have nn (i k) : 0 ≤ loss i k := by
    unfold loss
    split
    · exact le_rfl
    · rename_i e
      exact neg_nonneg.mpr (sum_nonpos fun _ hw => neg e hw)
  have more (i) : (∑ k, loss i k) < ∑ w ∈ P i, g i w := by
    have h : (∑ w, g i w) ≤ ∑ k, ∑ w ∈ P k, g i w := by
      simp only [P,sum_filter]
      rw [sum_comm (s := (univ : Finset I))]
      apply sum_le_sum
      intro w _
      by_cases h : ∃ k, 0 < g k w
      · obtain ⟨k,hk⟩ := h
        rw [sum_eq_single k, ite_eq_left hk]
        · intro j _ hj
          exact ite_eq_right fun t => hj (hg.single _ _ _ t hk)
        · simp
      · push Not at h
        simpa [not_lt.mpr (h _)] using h i
    rw [← add_sum_erase univ (fun k => loss i k) (mem_univ i)]
    rw [← add_sum_erase univ (fun k => ∑ w ∈ P k, g i w) (mem_univ i)] at h
    have z : ∑ k ∈ univ.erase i, loss i k = -(∑ k ∈ univ.erase i, ∑ w ∈ P k, g i w) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1.symm
    rw [z,show loss i i = 0 by simp [loss]]
    linarith [hw i]
  let D := fun i (S : Finset I) => ∑ k ∈ S, loss i k
  have mono (i) : Monotone (D i) :=
    fun _ _ h => sum_le_sum_of_subset_of_nonneg h fun k _ _ => nn i k
  have pick (i : I) (S : Finset I) : ∃ u : Finset J, u ⊆ P i ∧ D i S < ∑ w ∈ u, g i w ∧
      ∀ v ⊆ P i, v.card < u.card → ∑ w ∈ v, g i w ≤ D i S := by
    let s := (P i).powerset.filter fun v => D i S < ∑ w ∈ v, g i w
    have h : P i ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      (mono i (subset_univ S)).trans_lt (more i)⟩
    obtain ⟨u,hu,mi⟩ := exists_min_image s Finset.card ⟨_,h⟩
    refine ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
    intro v hv lt
    exact le_of_not_gt fun z => lt.not_ge (mi v (mem_filter.mpr ⟨mem_powerset.mpr hv,z⟩))
  choose U sub large small using pick
  have pos (i S) : 0 < (U i S).card := by
    have z : 0 < ∑ w ∈ U i S, g i w :=
      (sum_nonneg fun k _ => nn i k).trans_lt (large i S)
    by_contra! e
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e),sum_empty] at z
    exact lt_irrefl _ z
  refine ⟨fun i S => (U i S).card,pos,?_,?_,?_,partition,fun i => card_le_card (sub i univ),?_⟩
  · intro i
    apply le_antisymm _ (pos i ∅)
    by_contra! lt
    obtain ⟨w,hw⟩ := card_pos.mp (pos i ∅)
    have z := small i ∅ {w} (singleton_subset_iff.mpr (sub i ∅ hw)) (by simpa using lt)
    exact (hp.mp (sub i ∅ hw)).not_ge (by simpa [D] using z)
  · intro i S T h
    exact le_of_not_gt fun lt => ((mono i h).trans_lt (large i T)).not_ge
      (small i S _ (sub i T) lt)
  · exact (sum_le_sum fun i _ => card_le_card (sub i univ)).trans partition
  have any_small (i S) (V : Finset J) (lt : V.card < (U i S).card) : ∑ w ∈ V, g i w ≤ D i S := by
    let R := V.filter fun w => 0 < g i w
    have h : R ⊆ P i := fun w hv => hp.mpr (mem_filter.mp hv).2
    refine le_trans ?_ (small i S R h ((card_filter_le _ _).trans_lt lt))
    unfold R
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  have disj {i k : I} (e : i ≠ k) (S T) : Disjoint (U i S) (U k T) :=
    disjoint_left.mpr fun w h1 h2 =>
      e (hg.single _ _ w (hp.mp (sub i S h1)) (hp.mp (sub k T h2)))
  have wins {i k : I} (e : i ≠ k) (S T : Finset I) (out : k ∉ S) :
      D i S < ∑ w ∈ U i (insert k S) ∪ U k T, g i w := by
    rw [sum_union (disj e _ _)]
    have n : ∑ w ∈ P k \ U k T, g i w ≤ 0 :=
      sum_nonpos fun _ hw => neg e (mem_sdiff.mp hw).1
    have eq := sum_sdiff (f := g i) (sub k T)
    have a := large i (insert k S)
    unfold D at a ⊢
    rw [sum_insert out,show loss i k = -(∑ w ∈ P k, g i w) from ite_eq_right e] at a
    linarith
  intro i k e S T hs ht
  let X := U i (insert k S)
  let Y := U k (insert i T)
  obtain ⟨c,hc,_,bc⟩ := prefix_cap (g i) (X ∪ Y) _ _ (pos i S)
    (wins e S (insert i T) hs) (fun V _ => any_small i S V)
  obtain ⟨d,hd,_,bd⟩ := prefix_cap (g k) (X ∪ Y) _ _ (pos k T)
    (by rw [union_comm]; exact wins e.symm T (insert k S) ht) (fun V _ => any_small k T V)
  refine delay_race X Y (fun w => min 1 (g i w / c)) (fun w => min 1 (g k w / d))
    _ _ _ (pos i S) (pos k T) (disj e _ _) ?_ ?_ bc bd ?_
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e.symm (sub _ _ h)) hd.le)⟩
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e (sub _ _ h)) hc.le)⟩
  · intro V _ h
    exact (prefix_block G g hg i k e V h).imp
      (prefix_nonpos _ _ hc V) (prefix_nonpos _ _ hd V)

theorem prefix_law (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ, (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  obtain ⟨F,p,b,m,n,_,_,l⟩ := prefix_rows G g hg hw
  exact ⟨F,p,b,m,n,l⟩

#print axioms prefix_block
#print axioms prefix_rows
#print axioms prefix_law
end Replication.GraphMargin
end

/- From SplitBound.lean -/
/-!
# Unrestricted integer lower bounds from weighted cuts
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

theorem delay_reserve (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ Z : I → I → ℕ, 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
      (∑ i, ∑ j, Z i j) ≤ 2 * ∑ j, w j ∧
      ∀ (H : Graph I) (p : I → I → ℕ), CutPrices G H p →
      ∃ b : I → Bool, ∀ i j, (if b i = b j then p i j else 0) ≤ Z i j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  obtain ⟨d,_,bound,edge⟩ :=
    activation G.q G.diag G.symm _ leg.single win (prefix_block G _ leg)
  obtain ⟨R,h⟩ := SplitFlow.direct G d (by
    intro i j pos
    have e := edge i j pos
    unfold SplitFlow.Can
    rw [G.symm j i]
    exact e)
  obtain ⟨Z,cost,ok⟩ := SplitFlow.reserve h
  refine ⟨Z,?_,ok⟩
  rw [card,sum_add_distrib] at bound
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at bound
  omega

theorem delay_cut_bound (G H : Graph I) (p : I → I → ℕ) (hp : CutPrices G H p)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ b : I → Bool, 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
      (∑ i, ∑ j, if b i = b j then p i j else 0) ≤ 2 * ∑ j, w j := by
  obtain ⟨Z,cost,ok⟩ := delay_reserve G g hg w hw
  obtain ⟨b,hb⟩ := ok H p hp
  exact ⟨b,(Nat.add_le_add_left (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j) _).trans cost⟩

/-- Prices from several subgraphs can be added when no edge is priced twice.
The different subgraphs need not have a common coloring. -/
theorem delay_cut_packing {L : Type*} [Fintype L] (G : Graph I) (H : L → Graph I)
    (p : L → I → I → ℕ) (hp : ∀ l, CutPrices G (H l) (p l))
    (unique : ∀ i j l k, 0 < p l i j → 0 < p k i j → l = k)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ b : L → I → Bool, 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
      (∑ l, ∑ i, ∑ j, if b l i = b l j then p l i j else 0) ≤ 2 * ∑ j, w j := by
  obtain ⟨Z,cost,ok⟩ := delay_reserve G g hg w hw
  choose b hb using fun l => ok (H l) (p l) (hp l)
  refine ⟨b,(Nat.add_le_add_left ?_ _).trans cost⟩
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ l, 0 < p l i j
  · obtain ⟨l,hl⟩ := h
    rw [sum_eq_single l]
    · exact hb l i j
    · intro k _ ne
      have z := Nat.eq_zero_of_not_pos (fun hk => ne (unique i j k l hk hl))
      simp [z]
    · simp
  push Not at h
  simp [Nat.eq_zero_of_le_zero (h _)]

#print axioms delay_reserve
#print axioms delay_cut_bound
#print axioms delay_cut_packing
end Replication.GraphMargin
end

/- From SplitBend.lean -/
/-!
# An order with one path of length two

Place a degree-two vertex between the two color classes of its deletion.
If its neighbors have opposite colors, the only path with at least two
edges passes through this vertex. Its weight is the product of the two
incident weights.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
variable {I : Type*} [Fintype I]

private theorem bend_rank (m : I) (c : I → Bool) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∀ i, f i < f m ↔ i ≠ m ∧ c i = false) ∧
      (∀ i, f m < f i ↔ i ≠ m ∧ c i = true) := by
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let f := fun i => (if i = m then n else if c i then 2*n else 0) + (e i).val
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Fin.ext
    have hi : (e i).val < n := (e i).isLt
    have hj : (e j).val < n := (e j).isLt
    unfold f at h
    split_ifs at h <;> omega
  have h : (e m).val < n := (e m).isLt
  constructor <;> intro i <;> have hi : (e i).val < n := (e i).isLt
  all_goals
    by_cases eq : i = m
    · simp [eq]
    · cases hc : c i <;> simp [f,eq,hc] <;> omega

private theorem bend_edges (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    2 * (∑ i, ∑ j, if f j < f i then G.q i j else 0) = ∑ i, ∑ j, G.q i j := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simp [h,not_lt.mpr h.le]
  · obtain rfl := hf h
    simp [G.diag]
  · simp [h,not_lt.mpr h.le,G.symm j i]

/-- The extra term counts the choices of edge labels on a → m → b. -/
theorem splitBend (G : Graph I) (m a b : I) (c : I → Bool)
    (hm : ∀ j, 0 < G.q m j ↔ j = a ∨ j = b)
    (hc : ∀ i j, i ≠ m → j ≠ m → 0 < G.q i j → c i ≠ c j)
    (ha : c a = false) (hb : c b = true) :
    ∃ f : I → ℕ, Function.Injective f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) := by
  obtain ⟨f,hf,low,high⟩ := bend_rank m c
  have am : f a < f m := (low a).mpr ⟨fun h =>
    ((hm a).mpr (.inl rfl)).ne' (by rw [h,G.diag]), ha⟩
  have mb : f m < f b := (high b).mpr ⟨fun h =>
    ((hm b).mpr (.inr rfl)).ne' (by rw [h,G.diag]), hb⟩
  have source (i : I) (hi : f i < f m) : paths G f i = 1 := by
    rw [paths,add_eq_left]
    apply sum_eq_zero
    intro j _
    split
    · rename_i h
      obtain ⟨ni,ci⟩ := (low i).mp hi
      obtain ⟨nj,cj⟩ := (low j).mp (h.trans hi)
      have z := Nat.eq_zero_of_not_pos (fun p => hc i j ni nj p (ci.trans cj.symm))
      rw [z,zero_mul]
    · rfl
  have mid : paths G f m = 1 + G.q m a := by
    rw [paths,sum_eq_single a]
    · rw [dite_eq_left am,source a am,mul_one]
    · intro j _ ne
      by_cases p : 0 < G.q m j
      · obtain rfl := ((hm j).mp p).resolve_left ne
        rw [dite_eq_right mb.not_gt]
      · simp [Nat.eq_zero_of_not_pos p]
    · simp
  have contribution (i j : I) :
      (if _h : f j < f i then G.q i j * paths G f j else 0) =
        (if f j < f i then G.q i j else 0) +
        (if j = m then if i = b then G.q m a * G.q m b else 0 else 0) := by
    by_cases jm : j = m
    · subst j
      by_cases ib : i = b
      · subst i
        simp [mb,mid,G.symm b m]
        ring
      by_cases p : 0 < G.q m i
      · obtain rfl := ((hm i).mp p).resolve_right ib
        simp [am.not_gt,ib]
      · simp [ib,G.symm i m,Nat.eq_zero_of_not_pos p]
    by_cases lt : f j < f i
    · by_cases p : 0 < G.q i j
      · have early : f j < f m := by
          rcases lt_or_gt_of_ne (hf.ne jm) with h | h
          · exact h
          obtain ⟨ni,ci⟩ := (high i).mp (h.trans lt)
          exact (hc i j ni jm p (ci.trans ((high j).mp h).2.symm)).elim
        simp [lt,source j early,jm]
      · simp [jm,Nat.eq_zero_of_not_pos p]
    · simp [jm,lt]
  have count (i : I) : paths G f i = 1 + (∑ j, if f j < f i then G.q i j else 0) +
      if i = b then G.q m a * G.q m b else 0 := by
    rw [paths]
    simp only [contribution,sum_add_distrib,add_assoc]
    simp
  refine ⟨f,hf,?_⟩
  simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    Nat.mul_add,bend_edges G f hf]
  simp

#print axioms splitBend
end Replication.GraphMargin
end

/- From SplitOdd.lean -/
/-!
# The minimum two-edge product as a sharp correction

One nonbipartite subgraph suffices for a lower bound. A minimum product
realized at a degree-two vertex separating the two colors of its deletion
gives the matching order.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]

/-- A nonbipartite subgraph raises the vertex-and-edge bound by the
smallest product of two consecutive edge weights inside the subgraph. -/
theorem delay_turn_bound {J : Type v} [Fintype J] (G H : Graph I)
    (sub : ∀ i j, 0 < H.q i j → 0 < G.q i j)
    (odd : ¬ ∃ b : I → Bool, ∀ i j, b i = b j → H.q i j = 0)
    (T : ℕ) (lo : ∀ i j k, j ≠ k → 0 < H.q i j → 0 < H.q i k → T ≤ G.q i j * G.q i k)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    2 * Fintype.card I + (∑ i, ∑ j, G.q i j) + 2 * T ≤ 2 * ∑ j, w j := by
  let p := fun i j => if 0 < H.q i j then T else 0
  have hp : CutPrices G H p := by
    refine ⟨sub,fun i j => by simp only [p,H.symm i j],?_,?_⟩
    · intro i j h
      by_contra n
      simp [p,n] at h
    · intro i j k ne a b
      simpa only [p,ite_eq_left a] using lo i j k ne a b
  obtain ⟨b,bound⟩ := delay_cut_bound G H p hp g hg w hw
  obtain ⟨i,j,e,h⟩ : ∃ i j, b i = b j ∧ 0 < H.q i j := by
    by_contra! no
    exact odd ⟨b,fun i j eq => Nat.eq_zero_of_le_zero (no i j eq)⟩
  have ne : i ≠ j := by rintro rfl; rw [H.diag] at h; omega
  let S := fun i => ∑ j, if b i = b j then p i j else 0
  have one (i j : I) (eq : b i = b j) (a : 0 < H.q i j) : T ≤ S i := by
    have t := single_le_sum (s := univ) (f := fun k => if b i = b k then p i k else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    simpa only [ite_eq_left eq,p,ite_eq_left a] using t
  have both := sum_le_sum_of_subset_of_nonneg (f := S) (subset_univ ({i,j} : Finset I))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne] at both
  have paid := (Nat.add_le_add (one i j e h) (one j i e.symm (by rwa [H.symm]))).trans both
  rw [two_mul T]
  exact (Nat.add_le_add_left paid _).trans bound

/-- A sharp result for a graph with one optimal two-edge path. The
witness subgraph can ignore other edges, including cheap pendant edges. -/
theorem delay_one_turn (G H : Graph I) (m a b : I) (c : I → Bool)
    (hm : ∀ j, 0 < G.q m j ↔ j = a ∨ j = b)
    (hc : ∀ i j, i ≠ m → j ≠ m → 0 < G.q i j → c i ≠ c j)
    (ha : c a = false) (hb : c b = true)
    (sub : ∀ i j, 0 < H.q i j → 0 < G.q i j)
    (odd : ¬ ∃ u : I → Bool, ∀ i j, u i = u j → H.q i j = 0)
    (lo : ∀ i j k, j ≠ k → 0 < H.q i j → 0 < H.q i k →
      G.q m a * G.q m b ≤ G.q i j * G.q i k) :
    ∃ f : I → ℕ, Cheapest G f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,hf,cost⟩ := splitBend G m a b c hm hc ha hb
  refine ⟨f,⟨hf,?_⟩,cost,legal_gains (order_form G f hf),unit_totals G f,?_⟩
  · intro t ht
    have z := delay_turn_bound G H sub odd _ lo _ (legal_gains (order_form G t ht))
      (paths G t) (fun i => (unit_totals G t i).symm ▸ one_pos)
    omega
  · intro J _ g hg w hw
    have z := delay_turn_bound G H sub odd _ lo g hg w hw
    omega

#print axioms delay_turn_bound
#print axioms delay_one_turn
end Replication.GraphMargin
end

/- From SplitCycle.lean -/
section
/-!
# Cutting an odd cycle at a prescribed vertex

An alternating coloring cannot close around the cycle. After removing
one vertex, clockwise distance from it colors the remaining path and
distinguishes its endpoints. Only the support of the weights matters.
-/
namespace Replication.GraphMargin

variable {n : ℕ} {G : Graph (Fin (2*n+3))}

/-- Consecutive labels and the closing edge carry positive weights. -/
def OddCycle (G : Graph (Fin (2*n+3))) : Prop :=
  ∀ i j, 0 < G.q i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 2*n+2 ∧ j.val = 0) ∨ (j.val = 2*n+2 ∧ i.val = 0)

theorem OddCycle.nonbipartite (h : OddCycle G) :
    ¬ ∃ b : Fin (2*n+3) → Bool, ∀ i j, b i = b j → G.q i j = 0 := by
  rintro ⟨b,hb⟩
  have flip (i j : Fin (2*n+3)) (e : i.val + 1 = j.val) : b i ≠ b j :=
    fun c => ((h i j).mpr (.inl e)).ne' (hb i j c)
  have twice : ∀ x y z : Bool, x ≠ y → y ≠ z → x = z := by decide
  have even (k : ℕ) (hk : k ≤ n+1) :
      b ⟨2*k,by omega⟩ = b ⟨0,by omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have a := flip ⟨2*k,by omega⟩ ⟨2*k+1,by omega⟩ rfl
      have c := flip ⟨2*k+1,by omega⟩ ⟨2*(k+1),by omega⟩ (by dsimp; omega)
      exact (twice _ _ _ a c).symm.trans (ih (by omega))
  have close := (h ⟨2*(n+1),by omega⟩ ⟨0,by omega⟩).mpr
    (.inr (.inr (.inl ⟨by dsimp; omega,rfl⟩)))
  exact close.ne' (hb _ _ (even (n+1) le_rfl))

/-- The successor and predecessor of the cut receive opposite colors. -/
theorem OddCycle.cut (h : OddCycle G) (m : Fin (2*n+3)) :
    ∃ (a b : Fin (2*n+3)) (c : Fin (2*n+3) → Bool),
      (∀ j, 0 < G.q m j ↔ j = a ∨ j = b) ∧
      (∀ i j, i ≠ m → j ≠ m → 0 < G.q i j → c i ≠ c j) ∧
      c a = false ∧ c b = true := by
  let a : Fin (2*n+3) := ⟨if m.val = 2*n+2 then 0 else m.val+1,by split <;> omega⟩
  let b : Fin (2*n+3) := ⟨if m.val = 0 then 2*n+2 else m.val-1,by split <;> omega⟩
  let d (i : Fin (2*n+3)) :=
    if m.val ≤ i.val then i.val - m.val else i.val + (2*n+3) - m.val
  have da : d a = 1 := by simp only [d,a]; split_ifs <;> omega
  have db : d b = 2*n+2 := by simp only [d,b]; split_ifs <;> omega
  refine ⟨a,b,fun i => decide (d i % 2 = 0),?_,?_,?_,?_⟩
  · intro j
    simp only [h m j, Fin.ext_iff, a, b]
    split_ifs <;> omega
  · intro i j hi hj hij
    have e := (h i j).mp hij
    have near : d i + 1 = d j ∨ d j + 1 = d i := by
      unfold d
      split_ifs <;> omega
    rw [ne_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  · simp [da]
  · rw [decide_eq_true_eq, db]
    omega

#print axioms OddCycle.nonbipartite
#print axioms OddCycle.cut
end Replication.GraphMargin
end

/- From GraphPentagon.lean -/
/-!
# The five-cycle in the graph margin manuscript

The indices 0,...,4 correspond to A,...,E. The theorem `lower` applies to
every finite legal table, with no restriction on its positive entries
beyond the unit upper bound and the pair exclusions.
-/
noncomputable section
namespace Replication.GraphMargin.Pentagon
open Finset
universe v

private theorem sum_five (a : Fin 5 → ℕ) :
    ∑ i, a i = a 0 + (a 1 + (a 2 + (a 3 + a 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def graph : Graph (Fin 5) where
  q := ![![0,2,0,0,3], ![2,0,5,0,0], ![0,5,0,3,0],
         ![0,0,3,0,4], ![3,0,0,4,0]]
  symm := by decide +kernel
  diag := by decide +kernel

def order : Fin 5 → ℕ := ![2,3,1,4,0]
def counts : Fin 5 → ℕ := ![4,14,1,8,1]

theorem entries (i : Fin 5) : paths graph order i = counts i := by
  let stepAt (s : Fin 5) := 1 + ∑ j, if order j < order s then graph.q s j * counts j else 0
  have he : ∀ s, stepAt s = counts s := by
    simp only [stepAt, sum_five]
    decide +kernel
  induction i using (measure order).wf.induction with
  | h i ih =>
    rw [paths, ← he i]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : order j < order i
    · rw [dite_eq_left e, ite_eq_left e, ih j e]
    · simp [e]

theorem lower {J : Type v} [Fintype J] (g : Fin 5 → J → ℝ) (hg : Legal graph g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) : 28 ≤ ∑ j, w j := by
  have cycle : OddCycle (n := 1) graph := by unfold OddCycle; decide +kernel
  have h := delay_turn_bound graph graph (fun _ _ h => h) cycle.nonbipartite
    6 (by decide +kernel) g hg w hw
  have cost : 2 * Fintype.card (Fin 5) + (∑ i, ∑ j, graph.q i j) + 2 * 6 = 56 := by
    simp only [sum_five, Fintype.card_fin]
    decide +kernel
  omega

theorem example_value : Function.Injective order ∧ (∑ i, counts i) = 28 ∧
    Legal graph (gains (ordered graph order)) ∧
    ∀ i, ∑ j, gains (ordered graph order) i j * (counts j : ℝ) = 1 := by
  have hi : ∀ i j, order i = order j → i = j := by decide +kernel
  refine ⟨fun i j => hi i j, by rw [sum_five]; decide +kernel, ?_, ?_⟩
  · exact legal_gains (order_form graph order (fun i j => hi i j))
  · intro i
    have eq : (fun a b : Fin 5 => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin 5)) := Subsingleton.elim _ _
    have totals := unit_totals graph order i
    rw [eq] at totals
    simpa only [entries] using totals

#print axioms entries
#print axioms lower
#print axioms example_value
end Replication.GraphMargin.Pentagon
end
