module
public import TetraStereo.WordOrder

@[expose] public section
/-!
# Graviterra · The lower and upper envelopes of additive composition
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Binary scores realize the earliest possible win. To realize the opposite
endpoint charge more than the horizon for leaving the target's closed set.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Graviterra.Filtration Graviterra.Scores Graviterra.DelaySpectrum
open scoped Classical

variable {V : Type} {C : Set V → Set V} {A : Set V} {i : V} {n T : ℕ}

def binary (C : Set V → Set V) (a : V) (Z : Column C) : ℕ :=
  if a ∈ Z.val then 0 else 1

private theorem escape (cl : Closed C) {A Z : Set V} {j : V} (hj : j ∈ C A)
    (closed : C Z = Z) (out : j ∉ Z) : ∃ k ∈ A, k ∉ Z := by
  by_contra! h
  have sub : A ⊆ Z := fun k hk => h k hk
  have mem := cl.2.2.1 _ _ sub hj
  rw [closed] at mem
  exact out mem

theorem letters_one (cl : Closed C) (i : V) (p : Column C → ℕ) (hp : ∀ Z, 1 ≤ p Z) :
    atBudget (sumRule (table C i p)) 1 = C := by
  funext A
  ext j
  rw [atBudget_one]
  simp only [onLetter,sumRule,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
  constructor
  · intro force
    let Z : Column C := ⟨C A, cl.2.2.2 A⟩
    obtain ⟨k,hk,le⟩ := force Z
    have mem : k ∈ Z.val := cl.2.1 A hk
    by_contra out
    have miss : j ∉ Z.val := out
    unfold table at le
    rw [ite_eq_right miss, ite_eq_left mem] at le
    have pos := hp Z
    split at le <;> omega
  · intro hj Z
    by_cases zj : j ∈ Z.val
    · obtain ⟨k,hk,_⟩ := escape cl hj cl.1 (Set.notMem_empty j)
      exact ⟨k,hk,by simp [table,zj]⟩
    by_cases cj : j ∈ C (insert i Z.val)
    · obtain ⟨k,hk,nk⟩ := escape cl hj Z.property zj
      refine ⟨k,hk,?_⟩
      unfold table
      rw [ite_eq_right zj, ite_eq_left cj, ite_eq_right nk]
      split
      · exact le_rfl
      exact hp Z
    obtain ⟨k,hk,nk⟩ := escape cl hj (cl.2.2.2 _) cj
    have notZ : k ∉ Z.val := fun hz => nk (cl.2.1 _ (Set.mem_insert_of_mem i hz))
    exact ⟨k,hk,by simp [table,zj,cj,notZ,nk]⟩

private theorem natural_binary_one (cl : Closed C) : atBudget (sumRule (binary C)) 1 = C := by
  by_cases ne : Nonempty V
  · obtain ⟨i⟩ := ne
    have eq : binary C = table C i (fun _ => 1) := by
      funext a Z
      simp [table,binary]
    rw [eq]
    exact letters_one cl _ _ (fun _ => le_rfl)
  funext B
  ext a
  exact (ne ⟨a⟩).elim

theorem natural_binary_lower (cl : Closed C) (hn : 1 ≤ n)
    (cov : Covers C i A n) : i ∉ atBudget (sumRule (binary C)) n A := by
  obtain ⟨X,miss,cover⟩ := cov
  let w (p : Fin n) : Column C := ⟨C (X p),cl.2.2.2 _⟩
  intro h
  obtain ⟨b,hb,le⟩ := h n hn le_rfl w
  refine (not_lt.mpr le) ?_
  suffices ∀ a ∈ A, (∑ j, binary C a (w j)) < (∑ j, binary C i (w j)) from this b hb
  intro a ha
  have eq (p) : binary C i (w p) = 1 := by simp [binary,w,miss p]
  obtain ⟨p,hp⟩ := cover a ha
  apply sum_lt_sum
  · intro q _
    rw [eq]
    unfold binary
    split <;> omega
  · refine ⟨p,mem_univ _,?_⟩
    rw [eq]
    simp [binary,w,cl.2.1 (X p) hp]

private theorem high_score (cl : Closed C) (Z : Column C) {a : V}
    (h : a ∉ C (insert i Z.val)) :
    table C i (fun _ => T+1) a Z = T+1 := by
  have hz : a ∉ Z.val := fun u => h (cl.2.1 _ (Or.inr u))
  simp [table,h,hz]

theorem natural_heavy_upper (cl : Closed C) (ht : n ≤ T)
    (win : i ∉ atBudget (sumRule (table C i (fun _ => T+1))) n A) :
    Compatible C i A n := by
  by_cases empty : A = ∅
  · subst A
    refine ⟨fun _ => ∅,fun _ => ?_,fun _ h => h.elim,fun _ => Set.empty_subset _⟩
    rw [cl.1]
    exact Set.notMem_empty _
  let t := table C i (fun _ => T+1)
  simp only [atBudget,Set.mem_ofPred_eq,not_forall,not_exists,not_and,sumRule,not_le] at win
  obtain ⟨k,hk,kn,w,beats⟩ := win
  have small : (∑ j, t i (w j)) ≤ T := by
    apply le_trans (sum_le_sum (s := univ) (fun j _ => table_self cl i (fun _ => T+1) (w j)))
    simpa using kn.trans ht
  have good (p : Fin k) : A ⊆ C (insert i (w p).val) := by
    intro a ha
    by_contra h
    have hsum : t a (w p) ≤ ∑ j, t a (w j) :=
      single_le_sum (f := fun j => t a (w j)) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have bound := (lt_of_le_of_lt hsum (beats a ha)).trans_le small
    unfold t at bound
    rw [high_score cl _ h] at bound
    omega
  have useful (a : V) (ha : a ∈ A) :
      ∃ p, i ∉ (w p).val ∧ a ∈ (w p).val := by
    by_contra! none
    apply (beats a ha).not_ge
    apply sum_le_sum
    intro p _
    by_cases e : i ∈ (w p).val
    · simp [table,e]
    · apply le_trans (table_self cl _ _ _)
      unfold table
      rw [ite_eq_right (none p e)]
      split <;> simp
  obtain ⟨a,ha⟩ := Set.ne_empty_iff_nonempty.mp empty
  obtain ⟨p,hp,_⟩ := useful a ha
  let f (q : Fin n) : Fin k := if h : q.val < k then
    if i ∈ (w ⟨q.val,h⟩).val then p else ⟨q.val,h⟩ else p
  refine ⟨fun q => (w (f q)).val,?_,?_,fun q => good (f q)⟩
  · intro q
    rw [(w (f q)).property]
    unfold f
    split_ifs <;> assumption
  · intro b hb
    obtain ⟨q,hq,hbq⟩ := useful b hb
    refine ⟨⟨q.val,q.isLt.trans_le kn⟩,?_⟩
    simpa [f,q.isLt,hq] using hbq

theorem real_cast {D : Type} (s : V → D → ℕ) :
    sumRule (fun i d => (s i d : ℝ)) = sumRule s := by
  funext k w a b
  apply propext
  simp only [sumRule]
  norm_cast

def ParetoRigid (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ (D E : Type) (R : RankingRule V D) (S : RankingRule V E),
    Pareto R → Pareto S → atBudget R 1 = C → atBudget S 1 = C →
      atBudget R n = atBudget S n

def RealRigid (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ (D E : Type) (s : V → D → ℝ) (t : V → E → ℝ),
    atBudget (sumRule s) 1 = C → atBudget (sumRule t) 1 = C →
      atBudget (sumRule s) n = atBudget (sumRule t) n

theorem any_horizon (cl : Closed C) (hn : 1 ≤ n) :
    (RealRigid C n ↔ ∀ i A, Covers C i A n → Compatible C i A n) ∧
    (RealRigid C n ↔ ParetoRigid C n) := by
  have fw : RealRigid C n → ∀ i A, Covers C i A n → Compatible C i A n := by
    intro rigid i A cov
    let s := binary C
    let t := table C i (fun _ => n+1)
    have agree := rigid _ _ (fun a d => (s a d : ℝ)) (fun a d => (t a d : ℝ))
    rw [real_cast,real_cast] at agree
    apply natural_heavy_upper cl le_rfl
    rw [← agree (natural_binary_one cl) (letters_one cl i (fun _ => n+1) (fun _ => Nat.succ_pos _))]
    exact natural_binary_lower cl hn cov
  have mid : (∀ i A, Covers C i A n → Compatible C i A n) → ParetoRigid C n := by
    intro repair D E R S H G base other
    funext A
    ext i
    apply not_iff_not.mp
    constructor
    · intro w
      apply G.wins hn
      rw [other]
      exact repair i A (base ▸ H.covers w)
    · intro w
      apply H.wins hn
      rw [base]
      exact repair i A (other ▸ G.covers w)
  have rev : ParetoRigid C n → RealRigid C n :=
    fun r D E s t => r D E _ _ (pareto_sum s) (pareto_sum t)
  exact ⟨⟨fw,rev ∘ mid⟩,mid ∘ fw,rev⟩

theorem universal_pair (cl : Closed C) :
    (RealRigid C 2 ↔ PairTest C) ∧ (PairTest C ↔ ∀ n, 1 ≤ n → ParetoRigid C n) := by
  have eq : RealRigid C 2 ↔ PairTest C := (any_horizon cl (by decide)).1
  exact ⟨eq,fun h n hn => (any_horizon cl hn).2.mp
    ((any_horizon cl hn).1.mpr fun i A => amplify cl h i A n),
    fun h => eq.mp ((any_horizon cl (by decide)).2.mpr (h 2 (by decide)))⟩

variable [Fintype V]

theorem binary_one (cl : Closed C) : closedBy (binary C) 1 = C := by
  rw [← sumRule_nat]
  exact natural_binary_one cl

theorem binary_lower (cl : Closed C) (hn : 1 ≤ n)
    (cov : Covers C i A n) : i ∉ closedBy (binary C) n A := by
  rw [← sumRule_nat]
  exact natural_binary_lower cl hn cov

theorem heavy_upper (cl : Closed C) (ht : n ≤ T)
    (win : i ∉ closedBy (table C i (fun _ => T+1)) n A) :
    Compatible C i A n := by
  rw [← sumRule_nat] at win
  exact natural_heavy_upper cl ht win

end Graviterra.Rigidity
end
