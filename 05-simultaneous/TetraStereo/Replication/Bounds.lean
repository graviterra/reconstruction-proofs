module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TetraStereo.Replication.Graph

@[expose] public section

-- Preserve the set-valued simplex API of the original source.
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-! Graviterra · Reconstruction under independent composition · Michael J Reale, Ph.D. and ChatGPT Astra (AI) -/

/- From SplitApex.lean -/
/-!
# Adjoining one vertex with prescribed incident weights

The added vertex has index none. The old indices are embedded by some.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

def apex (G : Graph I) (r : I → ℕ) : Graph (Option I) where
  q
    | none, none => 0
    | some i, none => r i
    | none, some i => r i
    | some i, some j => G.q i j
  symm := by rintro (_|i) (_|j) <;> first | rfl | exact G.symm i j
  diag := by rintro (_|i) <;> first | rfl | exact G.diag i

def hits [Fintype J] (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0

theorem apex_old (G : Graph I) (r : I → ℕ) (i j : I) :
    (apex G r).q (some i) (some j) = G.q i j := rfl

#print axioms apex_old
end Replication.GraphMargin
end

/- From SplitReverse.lean -/
section
/-!
# Reversing a weighted path count

Expand the product of the forward and backward path counts at each
vertex. The two expansions have the same edge terms by symmetry.
Cancel them to compare the singleton contributions.
-/

namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I]

private theorem path_product (G : Graph I) (f g : I → ℕ) :
    (∑ i, paths G f i * paths G g i) =
      (∑ i, paths G g i) + ∑ i, ∑ j,
        if f j < f i then G.q i j * paths G f j * paths G g i else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [paths, add_mul, one_mul, sum_mul]
  apply congrArg (paths G g i + ·)
  refine sum_congr rfl fun j _ => ?_
  by_cases h : f j < f i <;> simp [h]

/-- Reversing all strict comparisons preserves the total weighted path
count. Ties and an empty vertex set are allowed. -/
theorem reverse_cost (G : Graph I) (f : I → ℕ) :
    ∃ g : I → ℕ, (∀ i j, g i < g j ↔ f j < f i) ∧
      (∑ i, paths G g i) = ∑ i, paths G f i := by
  let g := fun i => (∑ j, f j) - f i
  have bound (i : I) : f i ≤ ∑ j, f j :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have rev (i j : I) : g i < g j ↔ f j < f i := by
    unfold g
    have hi := bound i
    have hj := bound j
    omega
  refine ⟨g, rev, ?_⟩
  have eq : (∑ i, paths G f i * paths G g i) =
      ∑ i, paths G g i * paths G f i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [path_product G f g, path_product G g f] at eq
  have edge :
      (∑ i, ∑ j, if f j < f i then G.q i j * paths G f j * paths G g i else 0) =
      ∑ i, ∑ j, if g j < g i then G.q i j * paths G g j * paths G f i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [rev, G.symm j i, mul_right_comm (G.q i j) (paths G f i)]
  rw [edge] at eq
  exact Nat.add_right_cancel eq

#print axioms reverse_cost
end Replication.GraphMargin
end

/- From SplitLift.lean -/
/-!
# Encoding input demands and output prices by two additional vertices

In the first extension a large price makes the new vertex precede all
its neighbors. In the second extension a large incident weight makes it
extremal in every cheap order, up to reversal.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

/-- Input demand 1 + r at each vertex. -/
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

theorem loaded_zero (G : Graph I) (f : I → ℕ) (i : I) :
    loaded G (fun _ => 0) f i = paths G f i := by
  induction i using (measure f).wf.induction with
  | h i ih =>
    rw [loaded,paths,add_zero]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [dite_eq_left e,dite_eq_left e,ih j e]
    · rw [dite_eq_right e,dite_eq_right e]

private theorem positive (G : Graph I) (f : I → ℕ) (i : I) :
    1 ≤ paths G f i := by rw [paths]; omega

private theorem neighbor (G : Graph I) (f : I → ℕ) (i j : I)
    (e : f j < f i) : 1 + G.q i j * paths G f j ≤ paths G f i := by
  conv_rhs => rw [paths]
  apply Nat.add_le_add_left
  have z := single_le_sum (s := univ)
    (f := fun k => if _h : f k < f i then G.q i k * paths G f k else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  simp only [dite_eq_left e] at z
  exact z

private theorem before (G : Graph I) (r : I → ℕ) (f : Option I → ℕ)
    (i : I) (ok : r i = 0 ∨ f none < f (some i)) :
    r i ≤ (if f none < f (some i) then
      (apex G r).q (some i) none * paths (apex G r) f none else 0) := by
  rcases ok with e|e
  · rw [e]
    exact Nat.zero_le _
  · rw [ite_eq_left e]
    exact Nat.le_mul_of_pos_right _ (positive _ _ _)

theorem load_bound (G : Graph I) (r : I → ℕ) (f : Option I → ℕ)
    (ok : ∀ i, r i = 0 ∨ f none < f (some i)) (i : I) :
    loaded G r (fun i => f (some i)) i ≤ paths (apex G r) f (some i) := by
  induction i using (measure (fun i => f (some i))).wf.induction with
  | h i ih =>
    rw [loaded,paths,Fintype.sum_option,add_assoc]
    apply Nat.add_le_add_left
    apply Nat.add_le_add (before G r f i (ok i))
    apply sum_le_sum
    intro j _
    by_cases e : f (some j) < f (some i)
    · simp only [dite_eq_left e,apex_old]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

theorem restrict_bound (G : Graph I) (r : I → ℕ) (f : Option I → ℕ) (i : I) :
    paths G (fun i => f (some i)) i ≤ paths (apex G r) f (some i) := by
  induction i using (measure (fun i => f (some i))).wf.induction with
  | h i ih =>
    conv_lhs => rw [paths]
    conv_rhs => rw [paths,Fintype.sum_option]
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro j _
    by_cases e : f (some j) < f (some i)
    · simp only [dite_eq_left e,apex_old]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

private theorem final_price (G : Graph I) (c : I → ℕ) (K : ℕ) (f : Option I → ℕ)
    (last : ∀ i, 0 < c i → f (some i) < f none) :
    K * (∑ i, c i * paths G (fun i => f (some i)) i) ≤
      ∑ i, paths (apex G (fun i => K * c i)) f i := by
  let H := apex G (fun i => K * c i)
  apply le_trans _ (single_le_sum (f := paths H f) (fun _ _ => Nat.zero_le _) (mem_univ none))
  conv_rhs => rw [paths,Fintype.sum_option]
  rw [mul_sum]
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  by_cases h : 0 < c i
  · rw [← mul_assoc]
    simp only [dite_eq_left (last i h)]
    exact Nat.mul_le_mul_left (K * c i) (restrict_bound G _ f i)
  · simp [Nat.eq_zero_of_not_pos h]

/-- An interior apex gives a length-two path with weight at least K².
An extremal apex realizes the price functional after reversal if needed. -/
theorem price_floor (G : Graph I) (c : I → ℕ) (K T : ℕ) (hK : T ≤ K)
    (hl : ∀ f : I → ℕ, Function.Injective f → T ≤ ∑ i, c i * paths G f i)
    (f : Option I → ℕ) (hf : Function.Injective f) :
    K*T ≤ ∑ v, paths (apex G (fun i => K * c i)) f v := by
  let H := apex G (fun i => K * c i)
  have endcase (g : Option I → ℕ) (hg : Function.Injective g)
      (last : ∀ i, 0 < c i → g (some i) < g none) :
      K*T ≤ ∑ v, paths H g v :=
    (Nat.mul_le_mul_left K (hl (fun i => g (some i))
      (fun _ _ h => Option.some.inj (hg h)))).trans (final_price G c K g last)
  by_cases last : ∀ i, 0 < c i → f (some i) < f none
  · exact endcase f hf last
  by_cases first : ∀ i, 0 < c i → f none < f (some i)
  · obtain ⟨g,rev,eq⟩ := reverse_cost H f
    have inj : Function.Injective g := by
      intro x y e
      apply hf
      exact le_antisymm (le_of_not_gt fun t => (ne_of_lt ((rev x y).mpr t)) e)
        (le_of_not_gt fun t => (ne_of_lt ((rev y x).mpr t)) e.symm)
    rw [← eq]
    exact endcase g inj fun i hi => (rev _ _).mpr (first i hi)
  push Not at first last
  obtain ⟨a,ha,ea⟩ := first
  obtain ⟨b,hb,eb⟩ := last
  have pa : f (some a) < f none := by
    refine lt_of_le_of_ne ea ?_
    intro e
    cases hf e
  have pb : f none < f (some b) := by
    refine lt_of_le_of_ne eb ?_
    intro e
    cases hf e
  have big : K ≤ paths H f none :=
    (Nat.le_mul_of_pos_right K ha).trans
      ((Nat.le_mul_of_pos_right _ (positive H f (some a))).trans
        ((Nat.le_add_left _ 1).trans (neighbor H f none (some a) pa)))
  have nb := neighbor H f (some b) none pb
  exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right K hb) (hK.trans big)).trans
    (((Nat.le_add_left _ 1).trans nb).trans
      (single_le_sum (f := paths H f) (fun _ _ => Nat.zero_le _) (mem_univ (some b))))

def sourcePrice (c : I → ℕ) (T : ℕ) : Option I → ℕ
  | none => T
  | some i => c i

/-- A source costing T either comes before its neighbors, injecting the
demands in the recursion, or costs at least 2T all by itself. -/
theorem demand_floor (G : Graph I) (r c : I → ℕ) (T : ℕ)
    (hl : ∀ f : I → ℕ, Function.Injective f → T ≤ ∑ i, c i * loaded G r f i)
    (f : Option I → ℕ) (hf : Function.Injective f) :
    T+T ≤ ∑ v, sourcePrice c T v * paths (apex G r) f v := by
  let H := apex G r
  rw [Fintype.sum_option]
  change T+T ≤ T * paths H f none + ∑ i, c i * paths H f (some i)
  by_cases ok : ∀ i, r i = 0 ∨ f none < f (some i)
  · apply Nat.add_le_add (Nat.le_mul_of_pos_right T (positive H f none))
    apply (hl (fun i => f (some i)) (fun _ _ e => Option.some.inj (hf e))).trans
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (load_bound G r f ok i)
  push Not at ok
  obtain ⟨i,hi,ei⟩ := ok
  have lt : f (some i) < f none := by
    refine lt_of_le_of_ne ei ?_
    intro e
    cases hf e
  have big : 2 ≤ paths H f none := by
    apply le_trans _ (neighbor H f none (some i) lt)
    exact Nat.add_le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero hi) (positive _ _ _)) 1
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left _ big).trans (Nat.le_add_right _ _)

#print axioms loaded_zero
#print axioms load_bound
#print axioms restrict_bound
#print axioms price_floor
#print axioms demand_floor
end Replication.GraphMargin
end

/- From SplitTable.lean -/
/-!
# Adjoining a probe and a rival to a legal score table

The fresh probe scores one on the fresh row. To make that row a sink,
charge it for each old hit and pay the total with extra fresh probes.
To make it a source, use a single fresh probe and charge the old rows.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

namespace SplitTable
variable [Fintype J]

private def table (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ) :
    Option I → Option J → ℝ
  | none, none => 1
  | none, some j => -(b j : ℝ)
  | some i, none => -(a i : ℝ)
  | some i, some j => g i j

private def word (w : J → ℕ) (n : ℕ) : Option J → ℕ
  | none => n
  | some j => w j

variable (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ)

private lemma fresh (v : Option J → ℕ) :
    (∑ j, table g a b none j * (v j : ℝ)) =
      (v none : ℝ) - ((∑ j, b j * v (some j) : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sum_neg_distrib,sub_eq_add_neg]

private lemma old (v : Option J → ℕ) (i : I) :
    (∑ j, table g a b (some i) j * (v j : ℝ)) =
      (∑ j, g i j * (v (some j) : ℝ)) - ((a i * v none : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sub_eq_add_neg,add_comm]

private lemma incident {G : Graph I} (hg : Legal G g) (i : I) (q : ℕ)
    (charge : q ≤ a i ∨ ∀ j, 0 < g i j → q ≤ b j)
    (v : Option J → ℕ) (short : (∑ j, v j) ≤ q + 1) :
    (∑ j, table g a b none j * (v j : ℝ)) ≤ 0 ∨
      (∑ j, table g a b (some i) j * (v j : ℝ)) ≤ 0 := by
  rw [fresh,old]
  rw [Fintype.sum_option] at short
  by_contra! wins
  have net : (a i * v none : ℕ) < ∑ j, v (some j) := by
    have cap : (∑ j, g i j * (v (some j) : ℝ)) ≤ ∑ j : J, (v (some j) : ℝ) :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (hg.cap i j)
    exact_mod_cast (sub_pos.mp wins.2).trans_le cap
  have paid : (∑ j, b j * v (some j)) < v none := by
    exact_mod_cast sub_pos.mp wins.1
  rcases charge with h | h
  · have := Nat.le_mul_of_pos_right (a i) (show 0 < v none by omega)
    omega
  obtain ⟨j,gj,wj⟩ : ∃ j, 0 < g i j ∧ 0 < v (some j) := by
    by_contra! no
    have nonpos : (∑ j, g i j * (v (some j) : ℝ)) ≤ 0 := by
      apply sum_nonpos
      intro j _
      rcases le_or_gt (g i j) 0 with u|u
      · exact mul_nonpos_of_nonpos_of_nonneg u (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_le_zero (no j u)]
    exact (sub_pos.mp wins.2).not_ge (nonpos.trans (Nat.cast_nonneg _))
  have cost := (h j gj).trans (Nat.le_mul_of_pos_right (b j) wj)
  have le := single_le_sum (s := univ) (f := fun j => b j * v (some j))
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have : q < v none := lt_of_le_of_lt (cost.trans le) paid
  omega

private lemma legal {G : Graph I} (hg : Legal G g) (r : I → ℕ)
    (charge : ∀ i, r i ≤ a i ∨ ∀ j, 0 < g i j → r i ≤ b j) :
    Legal (apex G r) (table g a b) := by
  constructor
  · rintro (_|i) (_|j)
    · exact le_rfl
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact hg.cap i j
  · rintro (_|i) (_|k) (_|j) <;> simp [table]
    exact hg.single i k j
  · rintro (_|i) (_|k) ne v short
    · exact (ne rfl).elim
    · exact incident g a b hg k _ (charge k) v short
    · exact (incident g a b hg i _ (charge i) v short).symm
    rw [old,old]
    rw [Fintype.sum_option] at short
    have h := hg.block i k (fun e => ne (congrArg some e)) (fun j => v (some j))
      (le_trans (Nat.le_add_left _ _) short)
    exact h.imp (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)
      (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)

end SplitTable
open SplitTable

/-- The sink pays exactly the indicated sum of weighted old hits. -/
theorem sink_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G r) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      (∑ j, v j) = 1 + ∑ j, w j + ∑ i, r i * hits g w i := by
  let b := fun j => ∑ i, if 0 < g i j then r i else 0
  let n := ∑ j, b j * w j
  refine ⟨table g 0 b,word w (1+n),legal g 0 b hg r ?_,?_,?_⟩
  · intro i
    right
    intro j pos
    have le := single_le_sum (s := univ) (f := fun i => if 0 < g i j then r i else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa [b,pos] using le
  · rintro (_|i)
    · rw [fresh,sub_pos]
      change (n : ℝ) < ((1+n : ℕ) : ℝ)
      exact_mod_cast (show n < 1+n by omega)
    · simpa [table,word] using hw i
  · have eq : n = ∑ i, r i * hits g w i := by
      simp only [n,b,hits,sum_mul,mul_sum]
      rw [sum_comm]
      simp [ite_mul,mul_ite]
    rw [Fintype.sum_option]
    simp only [word,eq]
    omega

/-- The source uses one fresh probe without changing any old hit count. -/
theorem source_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G r) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      hits u v none = 1 ∧ (∀ i, hits u v (some i) = hits g w i) := by
  refine ⟨table g r 0,word w 1,legal g r 0 hg r (fun _ => Or.inl le_rfl),?_,?_,?_⟩
  · rintro (_|i)
    · simp [table,word]
    · rw [old,sub_pos]
      simpa [word] using hw i
  · simp [hits,Fintype.sum_option,table,word]
  · intro i
    simp [hits,Fintype.sum_option,table,word]

#print axioms sink_table
#print axioms source_table
end Replication.GraphMargin
end

/- From SplitAmplify.lean -/
/-!
# Arbitrarily large integer delay gaps from one priced violation

Only the edge weights, table and word need vary with the size of the
requested gap. The two finite index types are fixed throughout.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Some legal word beats every ordering by strictly more than L. -/
def Gap (I J : Type*) [Fintype I] [Fintype J] (L : ℕ) : Prop :=
  ∃ (G : Graph I) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
      ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) + L < ∑ i, paths G f i

/-- One more rival and one more probe suffice for arbitrary prices. -/
theorem price_amplification (G : Graph I) (c : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * paths G f i)
    (L : ℕ) : Gap (Option I) (Option J) L := by
  let S := ∑ i, c i * hits g w i
  let K := S + (∑ j, w j) + L + 2
  obtain ⟨u,v,hu,hv,len⟩ := sink_table G (fun i => K * c i) g hg w hw
  refine ⟨_,u,v,hu,hv,fun f hf => ?_⟩
  simp only [mul_assoc,← mul_sum] at len
  have ge : S+1 ≤ K := by unfold K; omega
  have le := price_floor G c K (S+1) ge bad f hf
  rw [Nat.mul_succ] at le
  change (∑ j, v j) = 1 + ∑ j, w j + K * S at len
  have : 1 + (∑ j, w j) + L < K := by unfold K; omega
  omega

/-- The extra source accounts for arbitrary integral demands.
Its price is one more than the hit cost of the hypothesized violation. -/
theorem demand_amplification (G : Graph I) (r c : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * loaded G r f i)
    (L : ℕ) : Gap (Option (Option I)) (Option (Option J)) L := by
  let S := ∑ i, c i * hits g w i
  let T := S+1
  obtain ⟨u,v,hu,hv,one,old⟩ := source_table G r g hg w hw
  apply price_amplification (apex G r) (sourcePrice c T) u hu v hv _ L
  intro f hf
  apply lt_of_lt_of_le _ (demand_floor G r c T bad f hf)
  rw [Fintype.sum_option,one,mul_one]
  simp only [sourcePrice,old]
  exact Nat.add_lt_add_left (Nat.lt_succ_self S) _

#print axioms price_amplification
#print axioms demand_amplification
end Replication.GraphMargin
end

/- From SplitDichotomy.lean -/
/-!
# The exact lower bound, its priced version and bounded errors are equivalent
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]

theorem hits_budget {G : Graph I} {g : I → J → ℝ} (hg : Legal G g) (w : J → ℕ) :
    (∑ i, hits g w i) ≤ ∑ j, w j := by
  classical
  unfold hits
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ k, 0 < g k j
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single k, ite_eq_left hk]
    · intro i _ e
      exact ite_eq_right (fun hi => e (hg.single _ _ _ hi hk))
    · simp
  push Not at h
  simp [not_lt.mpr (h _)]

/-- Any ordinary violation produces arbitrarily large gaps. Every new
edge has the same weight, and all old edge weights stay fixed. -/
theorem cone_amplification (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) < ∑ i, paths G f i)
    (K : ℕ) (large : 2 * ((∑ j, w j) + 1) ≤ K) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G (fun _ => K)) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
        ∀ f : Option I → ℕ, Function.Injective f →
          (∑ j, v j) + K / 2 ≤ ∑ i, paths (apex G (fun _ => K)) f i := by
  obtain ⟨u,v,hu,hv,le⟩ := sink_table G (fun _ => K) g hg w hw
  refine ⟨u,v,hu,hv,fun f hf => ?_⟩
  rw [← mul_sum] at le
  have low := price_floor G (fun _ => 1) K ((∑ j, w j)+1) (by omega)
    (fun g hg => by simpa using bad g hg) f hf
  simp only [mul_one, Nat.mul_succ] at low
  have budget := Nat.mul_le_mul_left K (hits_budget hg w)
  omega

/-- Universal lower bound for every finite type of rivals and probes. -/
def OrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

/-- Output prices and input demands are independent and can vary by row. -/
def PricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

def BoundedGaps : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J], ∃ L, ¬ Gap I J L

theorem OrderLower.bounded (h : OrderLower.{u,v}) : BoundedGaps.{u,v} := by
  intro I J _ _
  refine ⟨0,?_⟩
  rintro ⟨G,g,w,hg,hw,bad⟩
  obtain ⟨f,hf,le⟩ := h I J G g hg w hw
  exact (bad f hf).not_ge le

theorem BoundedGaps.priced (h : BoundedGaps.{u,v}) : PricedLower.{u,v} := by
  intro I J _ _ G r c g hg w hw
  obtain ⟨L,hL⟩ := h (Option (Option I)) (Option (Option J))
  by_contra! bad
  exact hL (demand_amplification G r c g hg w hw bad L)

theorem PricedLower.order (h : PricedLower.{u,v}) : OrderLower.{u,v} := by
  intro I J _ _ G g hg w hw
  obtain ⟨f,hf,le⟩ := h I J G (fun _ => 0) (fun _ => 1) g hg w (by simpa using hw)
  simp only [one_mul,loaded_zero] at le
  exact ⟨f,hf,le.trans (hits_budget hg w)⟩

theorem order_iff_priced : OrderLower.{u,v} ↔ PricedLower.{u,v} :=
  ⟨fun h => h.bounded.priced, PricedLower.order⟩

theorem order_iff_bounded : OrderLower.{u,v} ↔ BoundedGaps.{u,v} :=
  ⟨OrderLower.bounded, fun h => h.priced.order⟩

theorem gap_dichotomy : OrderLower.{u,v} ∨
    ∃ (I : Type u) (J : Type v) (_fi : Fintype I) (_fj : Fintype J), ∀ L, Gap I J L := by
  by_cases h : OrderLower.{u,v}
  · exact Or.inl h
  right
  rw [order_iff_bounded, BoundedGaps] at h
  push Not at h
  exact h

#print axioms hits_budget
#print axioms cone_amplification
#print axioms order_iff_priced
#print axioms order_iff_bounded
#print axioms gap_dichotomy
end Replication.GraphMargin
end

/- From SplitExact.lean -/
/-!
# Unrestricted integer delay on every positively weighted odd cycle
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe v

/-- No order, coloring, or minimum is supplied by the caller. The
theorem finds a cheapest pair of incident edges and a legal order
attaining the resulting lower bound against all finite legal tables. -/
theorem odd_cycle_delay {n : ℕ} (G : Graph (Fin (2*n+3))) (h : OddCycle G) :
    ∃ (m a b : Fin (2*n+3)) (f : Fin (2*n+3) → ℕ),
      a ≠ b ∧ 0 < G.q m a ∧ 0 < G.q m b ∧
      (∀ i j k, j ≠ k → 0 < G.q i j → 0 < G.q i k →
        G.q m a * G.q m b ≤ G.q i j * G.q i k) ∧
      Cheapest G f ∧
      2 * (∑ i, paths G f i) = 2 * (2*n+3) + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : Fin (2*n+3) → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  choose a b c adj proper left right using h.cut
  let t := fun i => G.q i (a i) * G.q i (b i)
  obtain ⟨m,_,best⟩ := exists_min_image univ t univ_nonempty
  have lo : ∀ i j k, j ≠ k → 0 < G.q i j → 0 < G.q i k →
      G.q m (a m) * G.q m (b m) ≤ G.q i j * G.q i k := by
    intro i j k ne u v
    have z := best i (mem_univ i)
    rcases (adj i j).mp u with rfl|rfl <;> rcases (adj i k).mp v with rfl|rfl
    · exact (ne rfl).elim
    · exact z
    · rw [Nat.mul_comm (G.q i (b i))]
      exact z
    · exact (ne rfl).elim
  have ne : a m ≠ b m := by
    intro e
    have z := left m
    rw [e,right] at z
    contradiction
  obtain ⟨f,hf,count,legal,totals,least⟩ := delay_one_turn.{0,v} G G m (a m) (b m)
    (c m) (adj m) (proper m) (left m) (right m) (fun _ _ e => e) h.nonbipartite lo
  rw [Fintype.card_fin] at count
  have eq : (fun a b : Fin (2*n+3) => Classical.propDecidable (a = b)) =
      instDecidableEqFin (2*n+3) := Subsingleton.elim _ _
  rw [eq] at legal totals
  exact ⟨m,a m,b m,f,ne,(adj m _).mpr (Or.inl rfl),(adj m _).mpr (Or.inr rfl),
    lo,hf,count,legal,totals,least⟩

#print axioms odd_cycle_delay
end Replication.GraphMargin
end

/- From SplitPotential.lean -/
/-!
# Lower bounds from a cheaper graph with decreasing path counts

Use the reverse of the activation order. A cheaper graph H can charge
its path sum whenever its path counts grow by at least the edge factor.
Even the removed units of edge weight must still be paid once.
-/
noncomputable section
namespace Replication.GraphMargin.SplitFlow
open Finset
variable {I : Type*} [Fintype I]

private theorem local_cost {x a b p r q t : ℕ} (src : 1 ≤ p) (pos : 1 ≤ r) (room : a < x)
    (can : q * x ≤ (q+1)*a + b) (le : t ≤ q)
    (rise : t = 0 ∨ (t+1)*r ≤ p) :
    t*r*x + (q-t) ≤ p*a + r*b := by
  have eq : x = a+(x-a) := by omega
  have paid : q * (x-a) ≤ a+b := by
    rw [eq,Nat.mul_add,Nat.add_mul,Nat.one_mul] at can
    omega
  rcases rise with z|hi
  · subst t
    have rpay := Nat.le_mul_of_pos_left b pos
    have ppay := Nat.le_mul_of_pos_left a src
    have qpay := Nat.le_mul_of_pos_right q (show 0 < x-a by omega)
    simp only [zero_mul,zero_add,Nat.sub_zero]
    omega
  have inc : t*(x-a) + (q-t) ≤ a+b := by
    apply le_trans _ paid
    calc
      _ ≤ t*(x-a) + (q-t)*(x-a) := Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le le]
  have main := Nat.mul_le_mul_left r inc
  rw [Nat.mul_add,Nat.mul_add,← mul_assoc r t _, mul_comm r t] at main
  have extra := Nat.le_mul_of_pos_left (q-t) pos
  have first := Nat.mul_le_mul_right a hi
  rw [Nat.add_mul,one_mul,Nat.add_mul] at first
  conv_lhs => rw [eq,Nat.mul_add]
  omega

/-- Reverse rank makes the predecessors of i precisely its targets on
edges of G. Ties are allowed on pairs of weight zero. -/
theorem potential {G H : Graph I} {d : I → I → ℕ} (f : I → ℕ)
    (edge : ∀ i j, 0 < G.q i j →
      (f j < f i ∧ Can G d i j) ∨ (f i < f j ∧ Can G d j i))
    (le : ∀ i j, H.q i j ≤ G.q i j)
    (rise : ∀ i j, f j < f i → 0 < H.q i j →
      (H.q i j + 1) * paths H f j ≤ paths H f i) :
    2 * (∑ i, paths H f i) + (∑ i, ∑ j, (G.q i j - H.q i j)) ≤
      2 * ∑ i, (1 + ∑ j, d i j) := by
  let x := fun i => 1 + ∑ j, d i j
  let p := paths H f
  let bill := fun i j => if f j < f i then H.q i j * p j * x i else 0
  let paid := fun i j => p i * d i j
  have pos (i) : 1 ≤ p i := by unfold p; rw [paths]; omega
  have one (i j) (e : f j < f i) (c : Can G d i j) :
      bill i j + bill j i + (G.q i j - H.q i j) ≤ paid i j + paid j i := by
    simp only [bill,ite_eq_left e,ite_eq_right (not_lt.mpr e.le),add_zero]
    have room : d i j < x i := by
      have t := single_le_sum (s := univ) (f := d i) (fun _ _ => Nat.zero_le _) (mem_univ j)
      unfold x
      omega
    exact local_cost (pos i) (pos j) room c.2 (le i j)
      ((Nat.eq_zero_or_pos _).imp_right (rise i j e))
  have pair (i j) : bill i j + bill j i + (G.q i j - H.q i j) ≤ paid i j + paid j i := by
    by_cases h : 0 < G.q i j
    · rcases edge i j h with ⟨e,c⟩|⟨e,c⟩
      · exact one i j e c
      rw [add_comm (bill i j),add_comm (paid i j),G.symm,H.symm]
      exact one j i e c
    have z := Nat.eq_zero_of_not_pos h
    have v := Nat.eq_zero_of_le_zero ((le i j).trans_eq z)
    simp [bill,z,v,H.symm j i]
  have sum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
  have db := doubleSum bill
  simp only [sum_add_distrib] at sum db
  have dp := doubleSum paid
  simp only [sum_add_distrib] at dp
  have balance (i) : x i + (∑ j, bill i j) = p i + ∑ j, paid i j := by
    calc
      _ = p i * x i := by
        conv_rhs => unfold p; rw [paths,add_mul,one_mul,sum_mul]
        refine congrArg (x i + ·) (sum_congr rfl fun j _ => ?_)
        by_cases e : f j < f i <;> simp [e,bill,p]
      _ = _ := by simp only [x,Nat.mul_add,Nat.mul_one,mul_sum,paid]
  have t := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => balance i)
  rw [sum_add_distrib (f := x),sum_add_distrib (f := p)] at t
  change 2 * (∑ i, p i) + _ ≤ 2 * ∑ i, x i
  omega

/-- The path count grows by a full factor at every comparison in
a constant-weight complete graph. -/
theorem rise_uniform (H : Graph I) (q : ℕ) (base : ∀ i j, i ≠ j → H.q i j = q)
    (f : I → ℕ) (i j : I) (e : f j < f i) :
    (H.q i j + 1) * paths H f j ≤ paths H f i := by
  classical
  let W := fun i k => if f k < f i then H.q i k * paths H f k else 0
  have eq (i) : paths H f i = 1 + ∑ k, W i k := by
    conv_lhs => rw [paths]
    refine congrArg (1 + ·) (sum_congr rfl fun k _ => ?_)
    by_cases h : f k < f i <;> simp [W,h]
  have less : (∑ k ∈ univ.erase j, W j k) ≤ ∑ k ∈ univ.erase j, W i k := by
    apply sum_le_sum
    intro k hk
    by_cases a : f k < f j
    · have ne : i ≠ k := fun l => (a.trans e).ne (congrArg f l.symm)
      simp only [W,ite_eq_left a,ite_eq_left (a.trans e),base j k (mem_erase.mp hk).1.symm,base i k ne,le_refl]
    simp [W,a]
  have big := eq i
  have small := eq j
  rw [← add_sum_erase _ _ (mem_univ j)] at big small
  rw [show W i j = H.q i j * paths H f j by simp [W,e]] at big
  rw [show W j j = 0 by simp [W]] at small
  rw [Nat.add_mul,one_mul]
  omega

#print axioms potential
#print axioms rise_uniform
end Replication.GraphMargin.SplitFlow
end

/- From SplitUniform.lean -/
section
/-!
# Path totals for uniform edge weights

Appending a vertex to an initial segment adds one singleton path and
q extensions of every path already counted. The total therefore changes
from S to (q + 1) S + 1, independently of the order.
-/
namespace Replication.GraphMargin
open Finset

/-- Every injective ordering gives the same geometric sum, including
the empty graph and the case of zero edge weight. -/
theorem uniform_sum {I : Type*} [Fintype I] (H : Graph I) (q : ℕ)
    (base : ∀ i j, i ≠ j → H.q i j = q) (f : I → ℕ) (hf : Function.Injective f) :
    (∑ i, paths H f i) = ∑ k ∈ range (Fintype.card I), (q+1)^k := by
  classical
  have total (s : Finset I) (down : ∀ i ∈ s, ∀ j, f j < f i → j ∈ s) :
      (∑ i ∈ s, paths H f i) = ∑ k ∈ range s.card, (q+1)^k := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨i,hi,top⟩ := exists_max_image s f hs
      have before (j : I) : j ∈ s.erase i ↔ f j < f i := by
        rw [mem_erase]
        exact ⟨fun ⟨ne,hj⟩ => lt_of_le_of_ne (top j hj) (hf.ne ne),
          fun lt => ⟨fun e => lt.ne (congrArg f e), down i hi j lt⟩⟩
      have prev := ih (s.erase i) (erase_ssubset hi) fun j hj k hk =>
        (before k).mpr (hk.trans ((before j).mp hj))
      have last : paths H f i = 1 + q * ∑ j ∈ s.erase i, paths H f j := by
        have eq : s.erase i = univ.filter fun j => f j < f i := by
          ext j
          simp only [before, mem_filter, mem_univ, true_and]
        rw [paths, mul_sum, eq, sum_filter]
        apply congrArg (1 + ·)
        apply sum_congr rfl
        intro j _
        by_cases h : f j < f i
        · rw [dite_eq_left h, ite_eq_left h, base i j (fun e => h.ne (congrArg f e.symm))]
        · rw [dite_eq_right h, ite_eq_right h]
      rw [← sum_erase_add _ _ hi, last, prev, ← card_erase_add_one hi, sum_range_succ']
      simp only [pow_succ, pow_zero, ← sum_mul]
      ring
  simpa using total univ (fun _ _ _ _ => mem_univ _)

#print axioms uniform_sum
end Replication.GraphMargin
end

/- From SplitDense.lean -/
/-!
# A lower bound on dense heterogeneous graphs

One may keep any smaller graph whose path counts grow at least by
the incident factor on every oriented edge for the selected ranking.
A uniform complete graph always satisfies this condition.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A single ranking works for every qualifying comparison graph. -/
theorem delay_potential (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ f : I → ℕ, (∀ i j, 0 < G.q i j → f i ≠ f j) ∧
      ∀ H : Graph I, (∀ i j, H.q i j ≤ G.q i j) →
        (∀ i j, f j < f i → 0 < H.q i j →
          (H.q i j + 1) * paths H f j ≤ paths H f i) →
        2 * (∑ i, paths H f i) + (∑ i, ∑ j, (G.q i j - H.q i j)) ≤ 2 * ∑ j, w j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  obtain ⟨d,_,bound,edge⟩ :=
    activation G.q G.diag G.symm _ leg.single win (prefix_block G _ leg)
  obtain ⟨R,h⟩ := SplitFlow.direct G d (by
    intro i j pos
    have e := edge i j pos
    unfold SplitFlow.Can
    rw [G.symm j i]
    exact e)
  obtain ⟨r,hr⟩ := SplitFlow.rank h
  obtain ⟨f,rev,_⟩ := reverse_cost G r
  have arrow (i j) (a : R i j) : f j < f i ∧ SplitFlow.Can G d i j :=
    ⟨(rev _ _).mpr (hr i j a),(h.1 i j a).2.1⟩
  refine ⟨f,fun i j pos => ?_,fun H le rise => ?_⟩
  · rcases h.2 i j pos with a|a
    · exact (arrow i j a).1.ne'
    exact (arrow j i a).1.ne
  · rw [card] at bound
    exact (SplitFlow.potential f (fun i j pos =>
      (h.2 i j pos).imp (arrow i j) (arrow j i)) le rise).trans (Nat.mul_le_mul_left _ bound)

def constantGraph (I : Type*) (q : ℕ) : Graph I where
  q i j := if i = j then 0 else q
  symm i j := by simp [eq_comm]
  diag i := by simp

omit [Fintype I] in
theorem constantGraph_edge (q : ℕ) (i j : I) (ne : i ≠ j) :
    (constantGraph I q).q i j = q := ite_eq_right ne

/-- The geometric sum for the common minimum plus every excess edge unit. -/
theorem delay_dense (G : Graph I) (q : ℕ) (pos : 0 < q)
    (base : ∀ i j, i ≠ j → q ≤ G.q i j)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    2 * (∑ k ∈ range (Fintype.card I), (q+1)^k) +
      (∑ i, ∑ j, (G.q i j - q)) ≤ 2 * ∑ j, w j := by
  obtain ⟨f,strict,price⟩ := delay_potential G g hg w hw
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact strict i j (pos.trans_le (base i j ne)) eq
  let H := constantGraph I q
  have le (i j) : H.q i j ≤ G.q i j := by
    by_cases ne : i = j
    · subst j; simp [H.diag]
    rw [show H.q i j = q from constantGraph_edge q i j ne]
    exact base i j ne
  have eq (i j) : G.q i j - H.q i j = G.q i j - q := by
    by_cases ne : i = j
    · subst j; simp [G.diag]
    rw [show H.q i j = q from constantGraph_edge q i j ne]
  have z := price H le (fun i j e _ =>
    SplitFlow.rise_uniform H q (constantGraph_edge q) f i j e)
  simpa only [eq,uniform_sum H q (constantGraph_edge q) f inj] using z

#print axioms delay_potential
#print axioms constantGraph_edge
#print axioms delay_dense
end Replication.GraphMargin
end

/- From SplitEnds.lean -/
/-!
# Placing a changed edge at the ends of an order

An increasing path using the edge from the first vertex to the last
consists of that edge alone. Its weight therefore contributes exactly
once to the total.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

private theorem ends_rank (a b : I) (ne : a ≠ b) :
    ∃ f : I → ℕ, Function.Injective f ∧ (∀ i, f a ≤ f i) ∧ (∀ i, f i ≤ f b) := by
  classical
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let f := fun i => (if i = a then 0 else if i = b then 2*n else n) + (e i).val
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Fin.ext
    have hi : (e i).val < n := (e i).isLt
    have hj : (e j).val < n := (e j).isLt
    unfold f at h
    split_ifs at h <;> omega
  · intro i
    by_cases h : i = a
    · exact (congrArg f h.symm).le
    have ha : (e a).val < n := (e a).isLt
    simp only [f, ite_true, ite_eq_right h]
    split <;> omega
  · intro i
    by_cases h : i = b
    · exact (congrArg f h).le
    have hi : (e i).val < n := (e i).isLt
    simp only [f, ite_eq_right ne.symm, ite_true, ite_eq_right h]
    split <;> omega

/-- There is an injective order realizing just the direct increase in
edge weight, with no contribution from longer paths through the edge. -/
theorem ends_order (G H : Graph I) (a b : I) (z : ℕ) (ne : a ≠ b)
    (up : G.q b a = H.q b a + z)
    (same : ∀ i j, ¬(i = b ∧ j = a) → ¬(i = a ∧ j = b) → G.q i j = H.q i j) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, paths G f i) = (∑ i, paths H f i) + z := by
  classical
  obtain ⟨f, hf, low, high⟩ := ends_rank a b ne
  have ab := lt_of_le_of_ne (low b) (hf.ne ne)
  have first : paths H f a = 1 := by
    rw [paths, add_eq_left]
    exact sum_eq_zero fun j _ => dite_eq_right (low j).not_gt
  have count (i : I) : paths G f i = paths H f i + if i = b then z else 0 := by
    induction i using (measure f).wf.induction with
    | h i ih =>
      have term (j : I) :
          (if _h : f j < f i then G.q i j * paths G f j else 0) =
          (if _h : f j < f i then H.q i j * paths H f j else 0) +
            if j = a then (if i = b then z else 0) else 0 := by
        by_cases edge : i = b ∧ j = a
        · obtain ⟨ib, ja⟩ := edge
          subst i
          subst j
          simp [ab, ih a ab, ne, first, up]
        have zero : (if j = a then (if i = b then z else 0) else 0) = 0 := by
          by_cases ja : j = a
          · rw [ite_eq_left ja, ite_eq_right (fun ib => edge ⟨ib, ja⟩)]
          · rw [ite_eq_right ja]
        rw [zero, add_zero]
        by_cases lt : f j < f i
        · have jb : j ≠ b := fun h => (high i).not_gt (h ▸ lt)
          rw [dite_eq_left lt, dite_eq_left lt, same i j edge (fun h => jb h.2),
            ih j lt, ite_eq_right jb, add_zero]
        · rw [dite_eq_right lt, dite_eq_right lt]
      conv_lhs => rw [paths]
      conv_rhs => rw [paths]
      simp only [term, sum_add_distrib, add_assoc]
      simp
  exact ⟨f, hf, by simp [count, sum_add_distrib]⟩

#print axioms ends_order
end Replication.GraphMargin
end

/- From SplitHeavy.lean -/
/-!
# The exact unrestricted delay of a clique with one heavier edge
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]

/-- The larger edge can have arbitrarily large weight. Its excess adds
linearly even though the uniform part of the answer is exponential. -/
theorem heavy_edge_delay (G : Graph I) (a b : I) (q z : ℕ) (ne : a ≠ b) (pos : 0 < q)
    (up : G.q b a = q + z)
    (same : ∀ i j, i ≠ j → ¬(i = b ∧ j = a) → ¬(i = a ∧ j = b) → G.q i j = q) :
    ∃ f : I → ℕ, Cheapest G f ∧
      (∑ i, paths G f i) = (∑ k ∈ range (Fintype.card I), (q+1)^k) + z ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  let H := constantGraph I q
  have rev : G.q a b = q+z := (G.symm a b).trans up
  have base (i j : I) (h : i ≠ j) : q ≤ G.q i j := by
    by_cases u : i = b ∧ j = a
    · obtain ⟨rfl,rfl⟩ := u; omega
    by_cases v : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := v; omega
    exact (same i j h u v).symm.le
  have two : 2*z ≤ ∑ i, ∑ j, (G.q i j - q) := by
    let S := fun i => ∑ j, (G.q i j - q)
    have one (i j) (e : G.q i j = q+z) : z ≤ S i := by
      have t := single_le_sum (s := univ) (f := fun k => G.q i k - q)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      simpa only [e,Nat.add_sub_cancel_left] using t
    have t := sum_le_sum_of_subset_of_nonneg (f := S) (subset_univ ({a,b} : Finset I))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at t
    rw [two_mul]
    exact (Nat.add_le_add (one a b rev) (one b a up)).trans t
  have off (i j) (x : ¬(i = b ∧ j = a)) (y : ¬(i = a ∧ j = b)) :
      G.q i j = H.q i j := by
    by_cases ij : i = j
    · subst j; rw [G.diag,H.diag]
    exact (same i j ij x y).trans (constantGraph_edge q i j ij).symm
  obtain ⟨f,hf,cost⟩ := ends_order G H a b z ne
    (by rw [show H.q b a = q from constantGraph_edge q b a ne.symm,up]) off
  rw [uniform_sum H q (constantGraph_edge q) f hf] at cost
  refine ⟨f,⟨hf,?_⟩,cost,legal_gains (order_form G f hf),unit_totals G f,?_⟩
  · intro t ht
    have lower := delay_dense G q pos base _ (legal_gains (order_form G t ht))
      (paths G t) (fun i => (unit_totals G t i).symm ▸ one_pos)
    omega
  · intro J _ g hg w hw
    have lower := delay_dense G q pos base g hg w hw
    omega

#print axioms heavy_edge_delay
end Replication.GraphMargin
end

/- From DelayBalance.lean -/
/-!
# Balanced lists of forbidden words

Rescale each nonempty word to total mass n. A list admits scores
nonpositive on all its words but strictly positive on the full word
if and only if its convex hull misses the all-ones vector.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset Fiber
variable {n : ℕ}

def rescale (w : Fin n → ℕ) (j : Fin n) : ℝ :=
  (n : ℝ) / (∑ j, (w j : ℝ)) * w j

def Balanced (D : Finset (Fin n → ℕ)) : Prop :=
  ∃ p ∈ stdSimplex ℝ D, mean (fun w : D => rescale w.val) p = fun _ => 1

private theorem scalar (a : Fin n → ℝ) (w : Fin n → ℕ) :
    value a (rescale w) = (n : ℝ) / (∑ j, (w j : ℝ)) * ∑ j, a j * w j := by
  unfold value rescale
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem unit (w : Fin n → ℕ) (hw : 0 < ∑ j, w j) :
    ∑ j, rescale w j = (n : ℝ) := by
  have e : 0 < ∑ j, (w j : ℝ) := by exact_mod_cast hw
  simp only [rescale,← mul_sum,div_mul_cancel₀ _ e.ne']

theorem balance_iff (hn : 0 < n) (D : Finset (Fin n → ℕ))
    (hd : ∀ w ∈ D, 0 < ∑ j, w j) :
    ¬ Balanced D ↔
      ∃ a : Fin n → ℝ, (∀ j, a j ≤ 1) ∧ 0 < ∑ j, a j ∧
        ∀ w ∈ D, (∑ j, a j * (w j : ℝ)) ≤ 0 := by
  classical
  let f := fun w : D => rescale w.val
  let y : Fin n → ℝ := fun _ => 1
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro bad
    have sep : Disjoint (mean f '' stdSimplex ℝ D) ({y} : Set (Fin n → ℝ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p,hp,rfl⟩ h
      exact bad ⟨p,hp,h⟩
    obtain ⟨L,u,v,hL,hu,hV⟩ := geometric_hahn_banach_compact_closed
      (convex_means f) (compact_means f) (convex_singleton y) isClosed_singleton sep
    let a := fun j => L (Pi.single j (1 : ℝ)) - u/n
    have rep (z : Fin n → ℝ) : value a z = L z - u/n * ∑ j, z j := by
      conv_rhs => lhs; rw [pi_eq_sum_univ' z,map_sum]
      simp only [value,a,sub_mul,sum_sub_distrib,map_smul,smul_eq_mul,mul_sum]
      exact congrArg (· - _) (sum_congr rfl fun j _ => mul_comm _ _)
    have hy : 0 < ∑ j, a j := by
      have z := rep y
      have sy : (∑ j, y j) = n := by simp [y]
      rw [sy,div_mul_cancel₀ _ pos.ne'] at z
      simpa [value,y] using z.trans_gt (sub_pos.mpr (hu.trans (hV y rfl)))
    have ha (w : D) : (∑ j, a j * (w.val j : ℝ)) ≤ 0 := by
      have mem : f w ∈ mean f '' stdSimplex ℝ D := by
        refine ⟨_, single_mem_stdSimplex ℝ w,?_⟩
        ext j
        simp [mean,Pi.single_apply,ite_mul]
      have loss := rep (rescale w.val)
      rw [unit w.val (hd _ w.property), div_mul_cancel₀ _ pos.ne', scalar] at loss
      have hw : 0 < ∑ j, (w.val j : ℝ) := by exact_mod_cast hd w.val w.property
      by_contra! e
      exact (not_lt_of_ge (loss.le.trans (sub_nonpos.mpr (hL _ mem).le)))
        (mul_pos (div_pos pos hw) e)
    let c := 1 + ∑ j, |a j|
    have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
    have sum_div (z : Fin n → ℝ) : (∑ j, z j) / c = ∑ j, z j / c := by
      simp only [div_eq_mul_inv,sum_mul]
    refine ⟨fun j => a j / c,fun j => (div_le_one hc).mpr ?_,?_,?_⟩
    · exact (le_abs_self _).trans ((single_le_sum (f := fun j => |a j|)
        (fun _ _ => abs_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left one_pos.le))
    · rw [← sum_div]
      exact div_pos hy hc
    · intro w hw
      simp only [div_mul_eq_mul_div, ← sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (ha ⟨w,hw⟩) hc.le
  · rintro ⟨a,_,p,h⟩ ⟨r,hr,e⟩
    have z : value a y ≤ 0 := by
      change mean f r = y at e
      rw [← e,value_mean]
      apply sum_nonpos
      intro w _
      apply mul_nonpos_of_nonneg_of_nonpos (hr.1 w)
      rw [show f w = rescale w.val from rfl,scalar]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg pos.le (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (h _ w.property)
    exact p.not_ge (by simpa [value,y] using z)

#print axioms balance_iff
end Replication.GraphMargin.DelayCover
end

/- From DelayPad.lean -/
/-!
# A fixed finite domain for short integer wins

Replace repeated probes by distinct positions and pad the resulting table
with zero columns. Tests on the new table may repeat arbitrary positions,
including the padding. Dropping the padding preserves scores and can only shorten a test.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem extend_win {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j)
    (e : J ↪ K) : ∃ u : I → K → ℝ, Legal G u ∧ ∀ i, 0 < ∑ k, u i k := by
  classical
  let u := fun i => Function.extend e (g i) (fun _ => 0)
  have hit (i j) : u i (e j) = g i j := e.injective.extend_apply _ _ _
  have miss (i k) (h : ¬∃ j, e j = k) : u i k = 0 := Function.extend_apply' _ _ _ h
  have total (i) (p : K → ℝ) : ∑ k, u i k * p k = ∑ j, g i j * p (e j) := by
    have z (k) (_ : k ∈ univ) (h : k ∉ univ.map e) : u i k * p k = 0 := by
      have hn : ¬∃ j, e j = k := by simpa only [mem_map,mem_univ,true_and] using h
      rw [miss _ _ hn,zero_mul]
    rw [← sum_subset (subset_univ (univ.map e)) z,sum_map]
    simp only [hit]
  refine ⟨u,⟨?_,?_,?_⟩,?_⟩
  · intro i k
    by_cases h : ∃ j, e j = k
    · obtain ⟨j,rfl⟩ := h
      rw [hit]
      exact hg.cap i j
    · rw [miss i k h]
      exact zero_le_one
  · intro i l k hi hl
    by_cases h : ∃ j, e j = k
    · obtain ⟨j,rfl⟩ := h
      rw [hit] at hi hl
      exact hg.single i l j hi hl
    · rw [miss i k h] at hi
      exact (lt_irrefl _ hi).elim
  · intro i l ne w hs
    have bound : (∑ j, w (e j)) ≤ G.q i l + 1 := by
      have h := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (univ.map e))
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_map] at h
      exact h.trans hs
    rw [total i (fun k => (w k : ℝ)),total l (fun k => (w k : ℝ))]
    exact hg.block i l ne (fun j => w (e j)) bound
  · intro i
    have t := total i (fun _ => 1)
    simp only [mul_one] at t
    exact (hw i).trans_eq t.symm

/-- A strict win of length at most n gives a legal table on exactly n
positions whose all-ones word wins. -/
theorem pad_win {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) (n : ℕ) (hn : (∑ j, w j) ≤ n) :
    ∃ u : I → Fin n → ℝ, Legal G u ∧ ∀ i, 0 < ∑ j, u i j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  have bound : Fintype.card (Σ j, Fin (w j)) ≤ Fintype.card (Fin n) := by
    rw [card,Fintype.card_fin]; exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  exact extend_win G _ leg win e

universe v

/-- Testing a single table size suffices even when the original probe
type is allowed to live in an arbitrary universe. -/
theorem pad_iff {I : Type*} [Fintype I] (G : Graph I) (n : ℕ) :
    (∃ (J : Type v) (_ : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
      Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ (∑ j, w j) ≤ n) ↔
    ∃ u : I → Fin n → ℝ, Legal G u ∧ ∀ i, 0 < ∑ j, u i j := by
  constructor
  · rintro ⟨J,inst,g,w,hg,hw,hn⟩
    exact pad_win G g hg w hw n hn
  · rintro ⟨u,hu,h⟩
    let e : Fin n ↪ ULift.{v} (Fin n) := Equiv.ulift.symm.toEmbedding
    obtain ⟨g,hg,hw⟩ := extend_win G u hu h e
    exact ⟨_,inferInstance,g,fun _ => 1,hg,by simpa using hw,by simp⟩

#print axioms pad_win
#print axioms pad_iff
end Replication.GraphMargin
end

/- From DelayCover.lean -/
/-!
# An exact finite convex-hull criterion for the unrestricted delay

For every short word and every pair it tests, mark at least one of
the two rows as losing that word. The question is whether some marked
row must contain a balanced mixture. All repeated positions are tested.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] (G : Graph I) {n : ℕ}

def words (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range ((∑ i, ∑ k, G.q i k) + 2)).filter fun w =>
    0 < (∑ j, w j) ∧ ∃ i k, i ≠ k ∧ (∑ j, w j) ≤ G.q i k + 1

def covers (n : ℕ) : Finset (I → Finset (Fin n → ℕ)) :=
  (Fintype.piFinset fun _ => (words G n).powerset).filter fun D =>
    ∀ i k, i ≠ k → ∀ w ∈ words G n, (∑ j, w j) ≤ G.q i k + 1 → w ∈ D i ∨ w ∈ D k

theorem mem_words {i k : I} (e : i ≠ k) (w : Fin n → ℕ) (hp : 0 < ∑ j, w j)
    (hw : (∑ j, w j) ≤ G.q i k + 1) : w ∈ words G n := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hp,i,k,e,hw⟩
  intro j
  apply mem_range.mpr
  have a := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have b := single_le_sum (f := G.q i) (fun _ _ => Nat.zero_le _) (mem_univ k)
  have c := single_le_sum (f := fun r => ∑ s, G.q r s) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact lt_of_le_of_lt (a.trans hw) (Nat.succ_lt_succ (Nat.lt_succ_of_le (b.trans c)))

theorem realization (hn : 0 < n) :
    (∃ u : I → Fin n → ℝ, Legal G u ∧ ∀ i, 0 < ∑ j, u i j) ↔
    ∃ D ∈ covers G n, ∀ i, ¬ Balanced (D i) := by
  constructor
  · rintro ⟨u,hu,hw⟩
    let D := fun i => (words G n).filter fun w => (∑ j, u i j * (w j : ℝ)) ≤ 0
    refine ⟨D,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_powerset.mpr (filter_subset _ _),?_⟩,?_⟩
    · intro i k e w h l
      exact (hu.block i k e w l).imp (fun a => mem_filter.mpr ⟨h,a⟩)
        (fun a => mem_filter.mpr ⟨h,a⟩)
    · intro i
      exact (balance_iff hn _ (fun w h => (mem_filter.mp (mem_filter.mp h).1).2.1)).mpr
        ⟨u i,hu.cap i,hw i,fun w h => (mem_filter.mp h).2⟩
  · rintro ⟨D,hd,bad⟩
    obtain ⟨sub,h⟩ := mem_filter.mp hd
    have win (i : I) := (balance_iff hn (D i) fun w hw =>
      (mem_filter.mp (mem_powerset.mp (Fintype.mem_piFinset.mp sub i) hw)).2.1).mp (bad i)
    choose u cap pos neg using win
    have block (i k : I) (e : i ≠ k) (w : Fin n → ℕ) (hw : (∑ j, w j) ≤ G.q i k + 1) :
        (∑ j, u i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, u k j * (w j : ℝ)) ≤ 0 := by
      by_cases p : 0 < ∑ j, w j
      · exact (h i k e w (mem_words G e w p hw) hw).imp (neg i w) (neg k w)
      · have z (j) : w j = 0 := by
          have t := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ j)
          omega
        simp [z]
    refine ⟨u,⟨cap,?_,block⟩,pos⟩
    intro i k j hi hk
    by_contra e
    have a := block i k e (fun t => if t = j then 1 else 0) (by simp)
    simp [mul_ite,hi.not_ge,hk.not_ge] at a

/-- A finite family of convex hull tests. The dimension is the requested
word length, independent of how many probes an experiment could use. -/
theorem short_iff (hn : 0 < n) :
    (∃ (J : Type v) (_ : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
      Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ (∑ j, w j) ≤ n) ↔
    ∃ D ∈ covers G n, ∀ i, ¬ Balanced (D i) :=
  (pad_iff G n).trans (realization G hn)

/-- It suffices to test a single length just below the path minimum.
The matching upper bound follows from the ordered construction. -/
theorem path_test (f : I → ℕ) (hf : Cheapest G f)
    (cost : (∑ i, paths G f i) = n+1) (hn : 0 < n) :
    Legal G (gains (ordered G f)) ∧
    (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
    ((∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths G f i) ≤ ∑ j, w j) ↔
      ∀ D ∈ covers G n, ∃ i, Balanced (D i)) := by
  refine ⟨legal_gains (order_form G f hf.1),unit_totals G f,?_,?_⟩
  · intro lower D hd
    by_contra! bad
    obtain ⟨J,inst,g,w,hg,hw,hs⟩ := (short_iff.{u,v} G hn).mpr ⟨D,hd,bad⟩
    have := lower g hg w hw
    omega
  · intro hit J inst g hg w hw
    by_contra! small
    obtain ⟨D,hd,bad⟩ := (short_iff G hn).mp ⟨J,inst,g,w,hg,hw,by omega⟩
    obtain ⟨i,hi⟩ := hit D hd
    exact bad i hi

#print axioms mem_words
#print axioms realization
#print axioms short_iff
#print axioms path_test
end Replication.GraphMargin.DelayCover
end

/- From DelayRational.lean -/
/-!
# Rational nonnegative solutions for integer equations

A rational linear functional taking one to one preserves every equation.
If its image has a negative entry, move toward that image until at least
one coefficient vanishes. Eliminate that variable and repeat.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset

private theorem boundary {K : Type*} (s : Finset K) (a d : K → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hd : ∃ k ∈ s, 0 < d k) :
    ∃ (i : K) (t : ℝ), i ∈ s ∧ a i - t * d i = 0 ∧
      ∀ k ∈ s, 0 ≤ a k - t * d k := by
  classical
  have ne : (s.filter fun k => 0 < d k).Nonempty := by
    obtain ⟨k,hk,h⟩ := hd
    exact ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
  obtain ⟨i,hi,least⟩ := exists_min_image _ (fun k => a k / d k) ne
  obtain ⟨si,pi⟩ := mem_filter.mp hi
  refine ⟨i,a i / d i,si,by rw [div_mul_cancel₀ _ pi.ne',sub_self],?_⟩
  intro k hk
  apply sub_nonneg.mpr
  by_cases h : 0 < d k
  · exact (le_div_iff₀ h).mp (least k (mem_filter.mpr ⟨hk,h⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha i si) pi.le)
      (not_lt.mp h)).trans (ha k hk)

/-- Finitely many nonnegative coefficients can be made rational while
preserving an arbitrary family of equations with natural coefficients
and right-hand side one. -/
theorem rational_solution {J K : Type*} (s : Finset K) (g : J → K → ℕ)
    (a : K → ℝ) (ha : ∀ k ∈ s, 0 ≤ a k)
    (eq : ∀ j, ∑ k ∈ s, (g j k : ℝ) * a k = 1) :
    ∃ b : K → ℚ, (∀ k ∈ s, 0 ≤ b k) ∧ ∀ j, ∑ k ∈ s, (g j k : ℚ) * b k = 1 := by
  classical
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  induction s using Finset.eraseInduction generalizing a with
  | _ s ih =>
    let b := fun k => f (a k)
    have hb (j) : ∑ k ∈ s, (g j k : ℚ) * b k = 1 := by
      have h := congrArg f (eq j)
      rw [map_sum,hf] at h
      simpa only [b,← nsmul_eq_mul,map_nsmul] using h
    by_cases hn : ∀ k ∈ s, 0 ≤ b k
    · exact ⟨b,hn,hb⟩
    push Not at hn
    let d := fun k => a k - (b k : ℝ)
    have pos : ∃ k ∈ s, 0 < d k := by
      obtain ⟨k,hk,h⟩ := hn
      have neg : (b k : ℝ) < 0 := by exact_mod_cast h
      exact ⟨k,hk,sub_pos.mpr (neg.trans_le (ha k hk))⟩
    obtain ⟨i,t,hi,zero,nonneg⟩ := boundary s a d ha pos
    let u := fun k => a k - t * d k
    have eu (j) : ∑ k ∈ s.erase i, (g j k : ℝ) * u k = 1 := by
      have br : ∑ k ∈ s, (g j k : ℝ) * (b k : ℝ) = 1 := by exact_mod_cast hb j
      have ed : ∑ k ∈ s, (g j k : ℝ) * d k = 0 := by
        simp only [d,mul_sub,sum_sub_distrib,eq j,br,sub_self]
      have all : ∑ k ∈ s, (g j k : ℝ) * u k = 1 := by
        simp only [u,mul_sub,mul_left_comm _ t,sum_sub_distrib,← mul_sum,eq j,ed,mul_zero,sub_zero]
      rw [← add_sum_erase s (fun k => (g j k : ℝ) * u k) hi,
        show u i = 0 from zero,mul_zero,zero_add] at all
      exact all
    obtain ⟨v,hv,ev⟩ := ih i hi u (fun k h => nonneg k (mem_erase.mp h).2) eu
    refine ⟨fun k => if k = i then 0 else v k,?_,?_⟩
    · intro k hk
      dsimp only
      split
      · exact le_rfl
      · rename_i e
        exact hv k (mem_erase.mpr ⟨e,hk⟩)
    · intro j
      dsimp only
      rw [← add_sum_erase _ _ hi,ite_eq_left rfl,mul_zero,zero_add,← ev j]
      exact sum_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1]

#print axioms rational_solution
end Replication.GraphMargin.DelayCover
end

/- From DelayIntegral.lean -/
section
/-!
# Clearing the denominators of a finite cover

Multiplying the rational solution by the product of its denominators
gives natural multiplicities and the same positive total at every row.
-/
namespace Replication.GraphMargin.DelayCover
open Finset

theorem integer_solution {J K : Type*} (s : Finset K) (g : J → K → ℕ) (a : K → ℚ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (eq : ∀ j, ∑ k ∈ s, (g j k : ℚ) * a k = 1) :
    ∃ (b : K → ℕ) (m : ℕ), 0 < m ∧ ∀ j, ∑ k ∈ s, g j k * b k = m := by
  classical
  let d := fun k => (a k).den
  let m := ∏ k ∈ s, d k
  let b := fun k => (a k).num.toNat * ∏ t ∈ s.erase k, d t
  have scale (k : K) (hk : k ∈ s) : (b k : ℚ) = a k * m := by
    have hn : ((a k).num.toNat : ℚ) = ((a k).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (ha k hk))]
    unfold b
    rw [Nat.cast_mul, hn, ← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul]
    rw [show (a k).den * (∏ t ∈ s.erase k, d t) = m from mul_prod_erase s d hk]
  refine ⟨b,m,prod_pos (fun k _ => (a k).den_pos),fun j => ?_⟩
  apply Nat.cast_injective (R := ℚ)
  calc
    _ = (∑ k ∈ s, (g j k : ℚ) * a k) * m := by
      rw [Nat.cast_sum,sum_mul]
      exact sum_congr rfl fun k hk => by rw [Nat.cast_mul,scale k hk,mul_assoc]
    _ = (m : ℚ) := by rw [eq j,one_mul]

#print axioms integer_solution
end Replication.GraphMargin.DelayCover
end

/- From DelayTrade.lean -/
/-!
# The integer partition criterion

A balanced list is witnessed by at most n distinct words. With suitable
integer repetitions their concatenation uses every position the same
positive number of times.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset Fiber
universe u v
variable {n : ℕ}

def Trade (D : Finset (Fin n → ℕ)) : Prop :=
  ∃ s : Finset D, s.card ≤ n ∧ ∃ (b : D → ℕ) (m : ℕ), 0 < m ∧
    ∀ j, ∑ w ∈ s, w.val j * b w = m

theorem trade_iff (hn : 0 < n) (D : Finset (Fin n → ℕ))
    (hd : ∀ w ∈ D, 0 < ∑ j, w j) : Trade D ↔ Balanced D := by
  constructor
  · rintro ⟨s,_,b,m,hm,all⟩
    by_contra h
    obtain ⟨a,_,pos,neg⟩ := (balance_iff hn D hd).mp h
    have total : (∑ j, a j) * (m : ℝ) =
        ∑ w ∈ s, (∑ j, a j * (w.val j : ℝ)) * b w := by
      simp only [sum_mul]
      rw [sum_comm (s := s)]
      apply sum_congr rfl
      intro j _
      rw [← all j,Nat.cast_sum,mul_sum]
      simp only [Nat.cast_mul,mul_assoc]
    have high := mul_pos pos (show (0 : ℝ) < m by exact_mod_cast hm)
    rw [total] at high
    exact high.not_ge (sum_nonpos fun w _ => mul_nonpos_of_nonpos_of_nonneg
      (neg _ w.property) (Nat.cast_nonneg _))
  · rintro ⟨p,hp,e⟩
    let col := fun (j : Fin n) (w : D) => (w.val j : ℝ)
    let a := fun w : D => p w * ((n : ℝ) / ∑ j, (w.val j : ℝ))
    have nn : 0 ≤ a := fun w => mul_nonneg (hp.1 w)
      (div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    obtain ⟨s,x,c,hx,_,eq⟩ := sparse col a nn
    have row (j) : ∑ w ∈ s, col j w * x w = 1 := by
      refine (eq j).trans (Eq.trans ?_ (congrFun e j))
      apply sum_congr rfl
      intro w _
      unfold col a rescale
      ring
    obtain ⟨r,hr,h⟩ := rational_solution s (fun j w => w.val j) x hx row
    exact ⟨s,by simpa using c,integer_solution s _ r hr h⟩

variable {I : Type u} [Fintype I] (G : Graph I)

/-- Integer words suffice on both sides of the cover test. -/
theorem unrestricted_iff (f : I → ℕ) (hf : Cheapest G f)
    (cost : (∑ i, paths G f i) = n+1) (hn : 0 < n) :
    (∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths G f i) ≤ ∑ j, w j) ↔
      ∀ D ∈ covers G n, ∃ i, Trade (D i) := by
  classical
  rw [(path_test G f hf cost hn).2.2]
  apply forall_congr'
  intro D
  apply forall_congr'
  intro h
  apply exists_congr
  intro i
  apply (trade_iff hn _ ?_).symm
  intro w hw
  have sub := Fintype.mem_piFinset.mp (mem_filter.mp h).1 i
  exact (mem_filter.mp (mem_powerset.mp sub hw)).2.1

#print axioms trade_iff
#print axioms unrestricted_iff
end Replication.GraphMargin.DelayCover
end
