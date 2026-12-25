module
public import TetraStereo.WordBridge
public import TetraStereo.PairTest

@[expose] public section
/-!
# Graviterra · Word rankings preserving Pareto comparisons
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Letters have weak rankings. Aggregation must preserve unanimous weak preference
and preserve strict preference when only some of the letters tie.
This permits order-dependent aggregation and does not require an additive score.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Graviterra.Scores Graviterra.Filtration
open scoped Classical

variable {V D : Type} {A : Set V} {i : V} {n : ℕ}

/-- `R k w a b` means that label `b` scores at least as high as `a` on `w`. -/
abbrev RankingRule (V D : Type) := ∀ k : ℕ, (Fin k → D) → V → V → Prop

def onLetter (R : RankingRule V D) (d : D) : V → V → Prop := R 1 (fun _ => d)

def atBudget (R : RankingRule V D) (n : ℕ) (A : Set V) : Set V :=
  {i | ∀ k, 1 ≤ k → k ≤ n → ∀ w : Fin k → D, ∃ a ∈ A, R k w i a}

structure Pareto (R : RankingRule V D) : Prop where
  total : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b, R k w a b ∨ R k w b a
  chain : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b c, R k w a b → R k w b c → R k w a c
  weak : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b,
    (∀ j, onLetter R (w j) a b) → R k w a b
  strict : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b,
    (∀ j, onLetter R (w j) a b) → (∃ j, ¬ onLetter R (w j) b a) → ¬ R k w b a

variable {R : RankingRule V D}

theorem Pareto.closed [Nonempty D] (H : Pareto R) (hn : 1 ≤ n) :
    Closed (atBudget R n) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨d⟩ := ‹Nonempty D›
    refine Set.eq_empty_of_forall_notMem ?_
    intro i hit
    obtain ⟨a,ha,_⟩ := hit 1 le_rfl hn (fun _ => d)
    exact ha
  · intro A i hi k hk _ w
    exact ⟨i,hi,(H.total k hk w i i).elim id id⟩
  · intro A B sub i hit k hk kn w
    obtain ⟨a,ha,le⟩ := hit k hk kn w
    exact ⟨a,sub ha,le⟩
  · intro A
    apply Set.Subset.antisymm
    · intro i hit k hk kn w
      obtain ⟨b,hb,ib⟩ := hit k hk kn w
      obtain ⟨a,ha,ba⟩ := hb k hk kn w
      exact ⟨a,ha,H.chain _ hk _ _ _ _ ib ba⟩
    · intro i hit k hk _ w
      exact ⟨i,hit,(H.total k hk w i i).elim id id⟩

theorem atBudget_one : i ∈ atBudget R 1 A ↔ ∀ d, ∃ a ∈ A, onLetter R d i a := by
  constructor
  · intro h d
    exact h 1 le_rfl le_rfl (fun _ => d)
  · intro h k hk kl w
    obtain rfl := le_antisymm hk kl
    have e : w = fun _ => w 0 := funext fun j => congrArg w (Subsingleton.elim j 0)
    rw [e]
    exact h (w 0)

/-- Weak Pareto preservation gives the lower bound. -/
theorem Pareto.covers (H : Pareto R) (h : i ∉ atBudget R n A) :
    Covers (atBudget R 1) i A n := by
  simp only [atBudget,Set.mem_ofPred_eq,not_forall,not_exists,not_and] at h
  obtain ⟨k,hk,kn,w,hw⟩ := h
  apply pad_cover hk kn
  refine ⟨fun j => {a | ¬ onLetter R (w j) i a},?_,?_⟩
  · intro j hit
    obtain ⟨a,ha,le⟩ := atBudget_one.mp hit (w j)
    exact ha le
  · intro a ha
    change ∃ j, ¬ onLetter R (w j) i a
    by_contra! all
    exact hw a ha (H.weak k hk w i a all)

/-- A compatible cover induces one ranking with a strict gain against every rival. -/
theorem Pareto.wins (H : Pareto R) (hn : 1 ≤ n)
    (h : Compatible (atBudget R 1) i A n) : i ∉ atBudget R n A := by
  obtain ⟨X,miss,cover,compat⟩ := h
  have letter (j : Fin n) : ∃ d : D, ∀ x ∈ X j, ¬ onLetter R d i x := by
    by_contra! all
    exact miss j (atBudget_one.mpr all)
  choose w hw using letter
  intro hit
  obtain ⟨a,ha,le⟩ := hit n hn le_rfl w
  obtain ⟨p,hp⟩ := cover a ha
  refine H.strict n hn w a i (fun j => ?_) ⟨p, hw p a hp⟩ le
  obtain ⟨b,hb,ab⟩ := atBudget_one.mp (compat j ha) (w j)
  rcases hb with rfl | hb
  · exact ab
  · exact H.chain 1 le_rfl (fun _ => w j) _ _ _ ab ((H.total 1 le_rfl (fun _ => w j) i b).resolve_left (hw j b hb))

variable {M : Type} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]

def sumRule (s : V → D → M) : RankingRule V D :=
  fun _ w a b => (∑ j, s a (w j)) ≤ ∑ j, s b (w j)

theorem pareto_sum (s : V → D → M) : Pareto (sumRule s) := by
  have one (d : D) (a b : V) : onLetter (sumRule s) d a b ↔ s a d ≤ s b d := by
    simp [onLetter,sumRule]
  constructor
  · intro k _ w a b
    unfold sumRule
    exact le_total _ _
  · intro k _ w a b c x y
    unfold sumRule at *
    exact x.trans y
  · intro k _ w a b h
    exact sum_le_sum fun j _ => (one _ _ _).mp (h j)
  · intro k _ w a b h ex
    obtain ⟨j,hj⟩ := ex
    apply not_le_of_gt
    apply Finset.sum_lt_sum (fun l _ => (one (w l) a b).mp (h l))
    exact ⟨j,mem_univ _,lt_of_not_ge (fun le => hj ((one _ _ _).mpr le))⟩

/-- The rule on natural sums gives exactly the count-vector prefix closure. -/
theorem sumRule_nat [Fintype D] (s : V → D → ℕ) (n : ℕ) :
    atBudget (sumRule s) n = closedBy s n := by
  funext B
  ext j
  apply not_iff_not.mp
  rw [win_iff_list]
  simp only [atBudget,Set.mem_ofPred_eq,not_forall,not_exists,not_and,sumRule,not_le,exists_prop]

/-- Casting all scores from ℕ to ℝ leaves every prefix closure unchanged. -/
theorem sumRule_cast [Fintype D] (s : V → D → ℕ) (n : ℕ) :
    atBudget (sumRule (fun i d => (s i d : ℝ))) n = closedBy s n := by
  rw [← sumRule_nat]
  have eq : sumRule (fun i d => (s i d : ℝ)) = sumRule s := by
    funext k w a b
    apply propext
    simp only [sumRule]
    norm_cast
  rw [eq]

#print axioms Pareto.closed
#print axioms Pareto.covers
#print axioms Pareto.wins
#print axioms pareto_sum
#print axioms sumRule_nat
#print axioms sumRule_cast
/-- Under the pair test, one-letter data alone determine every word budget.
Both the set of labels and the alphabet may be infinite. -/
theorem Pareto.reconstruct (H : Pareto R) (test : PairTest (atBudget R 1)) (hn : 1 ≤ n) :
    i ∉ atBudget R n A ↔ Covers (atBudget R 1) i A n := by
  refine ⟨H.covers,fun cov => ?_⟩
  have : Nonempty D := by
    obtain ⟨X,miss,_⟩ := cov
    by_contra! empty
    exact miss ⟨0,hn⟩ (atBudget_one.mpr fun d => isEmptyElim d)
  exact H.wins hn (amplify (H.closed le_rfl) test i A n cov)

/-- Two rules can use different alphabets, different word orders, and different
aggregation laws. Agreement at one letter suffices under the pair test. -/
theorem Pareto.rigidity {E : Type} {S : RankingRule V E}
    (H : Pareto R) (G : Pareto S) (test : PairTest (atBudget R 1))
    (eq : atBudget R 1 = atBudget S 1) (m : ℕ) : atBudget R m = atBudget S m := by
  by_cases hm : 1 ≤ m
  · have test' : PairTest (atBudget S 1) := by rw [← eq]; exact test
    funext B
    ext j
    apply not_iff_not.mp
    rw [H.reconstruct test hm,G.reconstruct test' hm,eq]
  · have e : m = 0 := by omega
    funext B
    ext j
    constructor <;> intro _ k hk km <;> omega

theorem real_rigidity {E : Type} (s : V → D → ℝ) (t : V → E → ℝ)
    (test : PairTest (atBudget (sumRule s) 1))
    (eq : atBudget (sumRule s) 1 = atBudget (sumRule t) 1) (m : ℕ) :
    atBudget (sumRule s) m = atBudget (sumRule t) m :=
  (pareto_sum s).rigidity (pareto_sum t) test eq m

#print axioms Pareto.reconstruct
#print axioms Pareto.rigidity
#print axioms real_rigidity

end Graviterra.Rigidity
end
