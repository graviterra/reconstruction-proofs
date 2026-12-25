module
public import TetraStereo.WordOrder
public import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section
/-!
# Graviterra · Both envelopes attained by lexicographic addition
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A word accumulates the number of times a label lies outside an enlarged
section, then the number of times it lies outside the section itself.
Both counts add, and the first has absolute priority. Labels need not be finite.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Graviterra.Filtration Graviterra.DelaySpectrum
open scoped Classical

variable {V : Type} {C : Set V → Set V} {i : V} {A : Set V} {n : ℕ}

def lexScores (C : Set V → Set V) (T : Set V) (a : V) (Z : Column C) : ℕ ×ₗ ℕ :=
  toLex (if a ∈ C (T ∪ Z.val) then 0 else 1, if a ∈ Z.val then 0 else 1)

private theorem avoids (cl : Closed C) {j : V} {Z : Set V} (hj : j ∈ C A)
    (fix : C Z = Z) (miss : j ∉ Z) : ∃ a ∈ A, a ∉ Z := by
  by_contra! all
  have sub : A ⊆ Z := fun a ha => all a ha
  have h := cl.2.2.1 _ _ sub hj
  rw [fix] at h
  contradiction

theorem lex_one (cl : Closed C) (T : Set V) :
    atBudget (sumRule (lexScores C T)) 1 = C := by
  funext B
  ext j
  rw [atBudget_one]
  simp only [onLetter,sumRule,Fintype.sum_unique]
  constructor
  · intro h
    let Z : Column C := ⟨C B, cl.2.2.2 B⟩
    obtain ⟨a,ha,le⟩ := h Z
    by_contra hj
    have az : a ∈ Z.val := cl.2.1 _ ha
    have ah : a ∈ C (T ∪ Z.val) := cl.2.1 _ (Or.inr az)
    have jz : j ∉ Z.val := hj
    simp [lexScores,Prod.Lex.toLex_le_toLex,az,ah,jz] at le
  · intro hj Z
    by_cases jz : j ∈ Z.val
    · have jh : j ∈ C (T ∪ Z.val) := cl.2.1 _ (Or.inr jz)
      obtain ⟨a,ha,_⟩ := avoids cl hj cl.1 (Set.notMem_empty j)
      refine ⟨a,ha,?_⟩
      simp [lexScores,Prod.Lex.toLex_le_toLex,jh,jz]
      split <;> simp
      assumption
    by_cases jh : j ∈ C (T ∪ Z.val)
    · obtain ⟨a,ha,az⟩ := avoids cl hj Z.property jz
      refine ⟨a,ha,?_⟩
      simp [lexScores,Prod.Lex.toLex_le_toLex,jh,jz,az]
      split <;> simp
      assumption
    obtain ⟨a,ha,ah⟩ := avoids cl hj (cl.2.2.2 _) jh
    have az : a ∉ Z.val := fun hz => ah (cl.2.1 _ (Or.inr hz))
    exact ⟨a,ha,by simp [lexScores,jh,jz,ah,az]⟩

/-- The binary specialization attains the lower endpoint for all targets at once. -/
theorem lex_lower (cl : Closed C) (hn : 1 ≤ n) :
    i ∉ atBudget (sumRule (lexScores C Set.univ)) n A ↔ Covers C i A n := by
  constructor
  · intro win
    have cov := (pareto_sum _).covers win
    rw [lex_one cl] at cov
    exact cov
  · rintro ⟨X,miss,cover⟩ hit
    let w (p : Fin n) : Column C := ⟨C (X p),cl.2.2.2 _⟩
    obtain ⟨a,ha,le⟩ := hit n hn le_rfl w
    have all : C Set.univ = Set.univ := Set.Subset.antisymm (Set.subset_univ _) (cl.2.1 _)
    obtain ⟨p,hp⟩ := cover a ha
    apply not_lt_of_ge le
    apply sum_lt_sum
    · intro q _
      simp [lexScores,w,all,miss q,Prod.Lex.toLex_le_toLex]
      split <;> simp
    · refine ⟨p,mem_univ _,?_⟩
      simp [lexScores,w,all,miss p,cl.2.1 _ hp,Prod.Lex.toLex_lt_toLex]

private def priority : (ℕ ×ₗ ℕ) →+ ℕ where
  toFun p := (ofLex p).1
  map_zero' := rfl
  map_add' _ _ := rfl

#print axioms lex_one
#print axioms lex_lower

private theorem priority_toLex (x : ℕ × ℕ) : priority (toLex x) = x.1 := rfl

/-- Absolute priority realizes the latest compatible release at all budgets
for one fixed target, including permanent hiding when every cover fails. -/
theorem lex_upper (cl : Closed C) (hn : 1 ≤ n) :
    i ∉ atBudget (sumRule (lexScores C {i})) n A ↔ Compatible C i A n := by
  constructor
  · intro win
    by_cases empty : A = ∅
    · subst A
      refine ⟨fun _ => ∅,fun _ => ?_,fun _ h => h.elim,fun _ => Set.empty_subset _⟩
      rw [cl.1]
      exact Set.notMem_empty _
    simp only [atBudget, Set.mem_ofPred_eq, not_forall, not_exists, not_and, sumRule, not_le] at win
    obtain ⟨k,hk,kn,w,beat⟩ := win
    let s := lexScores C {i}
    have zero (j : Fin k) : priority (s i (w j)) = 0 := by
      have own : i ∈ C (insert i (w j).val) := cl.2.1 _ (Set.mem_insert _ _)
      simp [priority_toLex,s,lexScores,own]
    have good (j : Fin k) : A ⊆ C (insert i (w j).val) := by
      intro a ha
      have le : priority (∑ p, s a (w p)) ≤ priority (∑ p, s i (w p)) :=
        Prod.Lex.monotone_fst _ _ (beat a ha).le
      rw [map_sum,map_sum] at le
      have small := (single_le_sum (f := fun p => priority (s a (w p)))
        (fun _ _ => Nat.zero_le _) (mem_univ j)).trans le
      simp only [zero,sum_const_zero] at small
      by_contra outside
      simp [s,lexScores,priority_toLex,outside] at small
    have useful (a : V) (ha : a ∈ A) : ∃ p, i ∉ (w p).val ∧ a ∈ (w p).val := by
      by_contra! none
      apply (beat a ha).not_ge
      apply sum_le_sum
      intro p _
      have own : i ∈ C (insert i (w p).val) := cl.2.1 _ (Set.mem_insert _ _)
      have other := good p ha
      by_cases e : i ∈ (w p).val
      · simp only [lexScores,Set.singleton_union,own,other,ite_true]
        simp [e,Prod.Lex.toLex_le_toLex]
      · simp [lexScores,own,other,e,none p e]
    obtain ⟨a,ha⟩ := Set.ne_empty_iff_nonempty.mp empty
    obtain ⟨p,hp,_⟩ := useful a ha
    let f (q : Fin k) := if i ∈ (w q).val then p else q
    apply pad_compatible hk kn
    refine ⟨fun q => (w (f q)).val,?_,?_,fun q => good (f q)⟩
    · intro q
      rw [(w (f q)).property]
      unfold f
      split <;> assumption
    · intro b hb
      obtain ⟨q,hq,hbq⟩ := useful b hb
      exact ⟨q,by simpa [f,hq] using hbq⟩
  · intro cov
    apply (pareto_sum _).wins hn
    rwa [lex_one cl]

#print axioms lex_upper

/-- Agreement of just the binary and target-specific lexicographic tables
at length two decides the pair test. -/
theorem pair_iff_lex (cl : Closed C) :
    PairTest C ↔ ∀ i : V, ∀ A : Set V,
      i ∈ atBudget (sumRule (lexScores C Set.univ)) 2 A ↔
        i ∈ atBudget (sumRule (lexScores C {i})) 2 A := by
  constructor
  · intro test i B
    have h := (pareto_sum (lexScores C Set.univ)).rigidity (pareto_sum (lexScores C {i}))
      (by rwa [lex_one cl]) (by rw [lex_one cl,lex_one cl]) 2
    rw [h]
  · intro agree i B cov
    apply (lex_upper cl (by decide : 1 ≤ 2)).mp
    rw [← agree i B]
    exact (lex_lower cl (by decide)).mpr cov

/-- An arbitrary closure preserving the empty set is rigid for all Pareto
rules exactly when it passes the pair test, even on infinite label sets.
Necessity only uses the two lexicographic levels above. -/
theorem pair_iff_pareto (cl : Closed C) :
    PairTest C ↔ ∀ {D E : Type} (R : RankingRule V D) (S : RankingRule V E),
      Pareto R → Pareto S → atBudget R 1 = C → atBudget S 1 = C →
      ∀ n, atBudget R n = atBudget S n := by
  constructor
  · intro test D E R S hr hs r s
    exact hr.rigidity hs (by rwa [r]) (r.trans s.symm)
  · intro agree
    apply (pair_iff_lex cl).mpr
    intro i B
    rw [agree _ _ (pareto_sum _) (pareto_sum _) (lex_one cl Set.univ) (lex_one cl {i}) 2]

#print axioms pair_iff_lex
#print axioms pair_iff_pareto

end Graviterra.Rigidity
end
