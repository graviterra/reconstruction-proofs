module
public import TetraStereo.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Graviterra · Independent rounding of every two-sided edge
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]


/-- The two probabilities are fixed by one cell and the opposite order
uses the complementary probability. -/
def PairCoin (q : ℕ) (l k u v w z : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c ∧ 1 ≤ u*s.a ∧ 1 ≤ v*s.d ∧
    let p := (s.b:ℝ)+s.d-1
    let r := (s.c:ℝ)+s.a-1
    w = p/(p+r) ∧ z = r/(p+r)

def Coins (G : Graph I) (L : I → I → ℝ) (d : I → ℝ) (w : I → I → ℝ) : Prop :=
  ∀ i j, (Mixed L i j → PairCoin (G.q i j) (L i j) (L j i) (d i) (d j) (w i j) (w j i)) ∧
    (¬ Mixed L i j → w i j = if 0 < L i j then 1 else 0)

/-- For every oriented subset of the positive edges, the probability of
all comparisons in that subset factors into its one-edge probabilities.
An arc (u,v) means v precedes u. -/
def Independent (G : Graph I) (x : I → ℝ) (w : I → I → ℝ) : Prop :=
  ∃ (A : Type u) (_fa : Fintype A) (p : A → ℝ) (f : A → I → ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Function.Injective (f a)) ∧
    (∀ i, (∑ a, p a * paths G (f a) i) ≤ x i) ∧
    ∀ D : Finset (I × I), (∀ e ∈ D, 0 < G.q e.1 e.2 ∧ e.swap ∉ D) →
      (∑ a, p a * ∏ e ∈ D, (if f a e.2 < f a e.1 then (1:ℝ) else 0)) =
        ∏ e ∈ D, w e.1 e.2

variable {G : Graph I} {L w : I → I → ℝ} {d x : I → ℝ} {i j : I}

theorem PairCoin.swap {q : ℕ} {l k u v a b : ℝ} (h : PairCoin q l k u v a b) :
    PairCoin q k l v u b a := by
  obtain ⟨s,hl,hk,hu,hv,wa,wb⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  refine ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm,s.det,mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl,hv,hu,?_,?_⟩
  · rw [add_comm ((s.c:ℝ)+s.a-1)]
    exact wb
  · rw [add_comm ((s.c:ℝ)+s.a-1)]
    exact wa

omit [Fintype I] in
private theorem initial (h : Ready G L d) (i j : I) :
    ∃ a b, (Mixed L i j → PairCoin (G.q i j) (L i j) (L j i) (d i) (d j) a b) ∧
      (¬ Mixed L i j → a = if 0 < L i j then 1 else 0) ∧
      (¬ Mixed L j i → b = if 0 < L j i then 1 else 0) := by
  by_cases m : Mixed L i j
  · obtain ⟨s,a,b,c,e⟩ := h.mixed i j m
    let p := (s.b:ℝ)+s.d-1
    let r := (s.c:ℝ)+s.a-1
    exact ⟨p/(p+r),r/(p+r),fun _ => ⟨s,a,b,c,e,rfl,rfl⟩,
      fun z => (z m).elim,fun z => (z ⟨m.2,m.1⟩).elim⟩
  exact ⟨_,_,fun z => (m z).elim,fun _ => rfl,fun _ => rfl⟩

theorem coins_exist (h : Ready G L d) : ∃ w, Coins G L d w := by
  choose a b pair ni nj using initial h
  let r := Fintype.equivFin I
  let p i j := if r i ≤ r j then a i j else b j i
  refine ⟨p,fun i j => ⟨?_,?_⟩⟩
  · intro m
    have ne : r i ≠ r j := fun e => by
      obtain rfl := r.injective e
      exact m.1.ne' (h.form.1 i)
    rcases lt_or_gt_of_ne ne with e|e
    · simpa only [p,ite_eq_left e.le,ite_eq_right e.not_ge] using pair i j m
    rw [G.symm]
    simpa only [p,ite_eq_left e.le,ite_eq_right e.not_ge] using
      (pair j i ⟨m.2,m.1⟩).swap
  intro no
  unfold p
  split
  · exact ni i j no
  exact nj j i no

omit [Fintype I] in
theorem Coins.after (cw : Coins G L d w) (ne : i ≠ j) (pos : 0 < G.q i j) :
    Coins G (turn L i j (G.q i j)) (reset d i j) (turn w i j 1) := by
  intro a b
  by_cases ab : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := ab
    simp [Mixed,turn,ne.symm,pos]
  by_cases ba : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := ba
    simp [Mixed,turn,ne.symm]
  have forward : turn L i j (G.q i j) a b = L a b := by simp [turn,ab,ba]
  have back : turn L i j (G.q i j) b a = L b a := by simp [turn,and_comm (a:=b = _),ab,ba]
  have w1 : turn w i j 1 a b = w a b := by simp [turn,ab,ba]
  have w2 : turn w i j 1 b a = w b a := by simp [turn,and_comm (a:=b = _),ab,ba]
  constructor
  · intro m
    have orig : Mixed L a b := by simpa [Mixed,forward,back] using m
    obtain ⟨s,c,e,k,l,f,g⟩ := (cw a b).1 orig
    rw [forward,back,w1,w2]
    refine ⟨s,c,e,?_,?_,f,g⟩
    · unfold reset
      split
      · rw [one_mul]
        exact_mod_cast (show 1 ≤ s.a from s.ha)
      exact k
    unfold reset
    split
    · rw [one_mul]
      exact_mod_cast (show 1 ≤ s.d from s.hd)
    exact l
  · intro no
    rw [forward,w1]
    exact (cw a b).2 (by simpa [Mixed,forward,back] using no)

end Graviterra.Delay.Prefix
