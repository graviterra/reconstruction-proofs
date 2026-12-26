module
public import TetraStereo.AsymptoticFit
public import TetraStereo.AsymptoticOrder
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


def chargedSet (P N : J → Set I) (r : ℝ) (S : Set I) :=
  charged P N r (blocked P N r S)

def untouched (P N : J → Set I) (r : ℝ) (S : Set I) (j : J) :=
  ¬ ∃ i ∈ rest P N r S, active P N i j

def own (P N : J → Set I) (r : ℝ) (S : Set I) (x : J → ℝ) (j : J) :=
  if untouched P N r S j then x j else 0

def future (P N : J → Set I) (r : ℝ) (S : Set I) (x : J → ℝ) (j : J) :=
  if untouched P N r S j then 0 else x j

def block (P N : J → Set I) (r : ℝ) (S : Set I) (i : I) (j : J) :=
  if i ∈ chargedSet P N r S ∧ untouched P N r S j then rowGap P N r i j else 0

def drain (P N : J → Set I) (i : I) (j : J) : ℝ :=
  if i ∈ P j then 0 else if i ∈ N j then 1 else 0

theorem score_time (x : J → ℝ) (i : I) :
    score P N t x i = score P N r x i + (r-t)*evalR (drain P N) x i := by
  rw [eval_flip];unfold score;rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold drain rowGap;split_ifs <;> ring

theorem score_scale (a : ℝ) (x : J → ℝ) (i : I) :
    score P N r (a • x) i = a * score P N r x i := by simp [score,mul_sum,mul_assoc]

theorem score_plus (x y : J → ℝ) (i : I) :
    score P N r (x+y) i = score P N r x i + score P N r y i := by
  simp [score,add_mul,sum_add_distrib]

theorem disjoin (x : J → ℝ) :
    own P N r S x + future P N r S x = x := by
  ext j;simp [own,future];split <;> simp

theorem score_own (x : J → ℝ) (hi : i ∈ rest P N r S) :
    score P N t (own P N r S x) i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  unfold own
  split
  next h =>
    have a : i ∉ P j := fun p => h ⟨i,hi,Or.inl p⟩
    have b : i ∉ N j := fun p => h ⟨i,hi,Or.inr p⟩
    simp [rowGap,a,b]
  simp

theorem block_score (x : J → ℝ) (hi : i ∈ chargedSet P N r S) :
    evalR (block P N r S) x i = score P N r (own P N r S x) i := by
  rw [eval_flip]
  refine sum_congr rfl fun j _ => ?_
  simp [block,hi,own,ite_mul,mul_ite]

theorem off_score (x : J → ℝ) (hi : i ∉ chargedSet P N r S) :
    evalR (block P N r S) x i = 0 := by simp [evalR,block,hi]

theorem own_ok (h : OK P N r S x) : own P N r S x = x := by
  ext j;unfold own;split
  · rfl
  next e =>
    obtain ⟨i,hi,hj⟩ := not_not.mp e
    exact (vanish hi h j hj).symm

theorem block_zero (h : OK P N r S x) : evalR (block P N r S) x = 0 := by
  ext i
  by_cases hi : i ∈ chargedSet P N r S
  · rw [block_score x hi, own_ok h]
    exact le_antisymm (hi.1.2 x h) (h.2 i hi.1.1)
  exact off_score _ hi

theorem block_ok (h : ∀ j, 0 ≤ x j) (hx : ∀ i, 0 ≤ evalR (block P N r S) x i) :
    OK P N r (blocked P N r S) (own P N r S x) := by
  refine ⟨fun j => by unfold own;split;exact h _;exact le_rfl,fun i hi => ?_⟩
  by_cases a : i ∈ chargedSet P N r S
  · rw [← block_score x a];exact hx i
  rw [score_own (S:=S) x ⟨hi,a⟩]

variable [Fintype I]

theorem block_inert : Inert (block P N r S) := by
  intro x h hx
  refine funext fun i => le_antisymm ?_ (hx i)
  by_cases a : i ∈ chargedSet P N r S
  · rw [block_score x a]
    exact dead P N r S _ (block_ok h hx) i a.1
  exact (off_score _ a).le

end Graviterra.Capped.Peel
