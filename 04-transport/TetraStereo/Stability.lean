module
public import TetraStereo.Transport

@[expose] public section
/-!
# Graviterra · Stabilization by transport
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Cost
open Replication.FiniteBudget Graviterra.Uniform Finset
open scoped Classical

private def reachable (d : ℕ) : Set ℕ :=
  {n | ∃ M : ℕ, 0 < M ∧
    ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
      Fintype.card D = d ∧ Fintype.card I = n ∧ Premise M g}

private lemma start (d : ℕ) (hd : 3 ≤ d) : 2 ∈ reachable d := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let v (k : Fin d) : ℝ := if k = i then 1 else -1
  let g (b : Bool) (k : Fin d) := if b then v k else -v k
  let w (k : Fin d) : Word (Fin d) 1 := ⟨unit k, by simp [unit,cost]⟩
  have select (k) (u : Fin d → ℝ) : total u (w k).val = u k := by
    simp [w,unit,total,ite_mul]
  refine ⟨1,by decide,Bool,Fin d,inferInstance,inferInstance,g,Fintype.card_fin d,
    by simp,?_,?_⟩
  · intro x
    by_cases small : total v x.val ≤ 0
    · exact ⟨true,small⟩
    refine ⟨false,?_⟩
    simp [g,total,sum_neg_distrib]
    exact le_of_not_ge small
  intro b
  cases b
  · refine ⟨w i,?_⟩
    rintro (_|_) h
    · contradiction
    rw [select]; simp [g,v]
  refine ⟨w j,?_⟩
  rintro (_|_) h
  · rw [select]; simp [g,v,show j ≠ i by simp [j,i]]
  contradiction

/-- The maximum over all finite positive budgets is achieved at one
budget and by both extrema at every sufficiently large budget. -/
theorem stabilization (d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, 0 < M ∧ (∀ n, 0 < n → H d n ≤ H d M) ∧
      ∃ K : ℕ, ∀ N, K ≤ N → J d N = H d M ∧ H d N = H d M := by
  have bound : BddAbove (reachable d) := by
    refine ⟨2^d - 1,?_⟩
    rintro n ⟨M,_,I,D,_,_,g,rfl,rfl,p⟩
    exact finite_helly (minimal_avg g p)
  have best := Nat.sSup_mem (show (reachable d).Nonempty from ⟨2,start d hd⟩) bound
  have big := le_csSup bound (start d hd)
  obtain ⟨M,hm,I,D,_,_,g,dim,card,p⟩ := best
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have peak : ∀ n, 0 < n → H d n ≤ sSup (reachable d) := by
    intro n hn
    apply csSup_le'
    rintro t ⟨I',D',_,_,g',hD,hI,h⟩
    exact le_csSup bound ⟨n,hn,I',D',inferInstance,inferInstance,g',hD,hI,h⟩
  have max : H d M = sSup (reachable d) := le_antisymm (peak _ hm) (by
    rw [←card,←dim]
    exact le_H g p)
  obtain ⟨K,guarantee⟩ := transport g p (by omega)
  refine ⟨M,hm,by rw [max];exact peak,K+1,fun N hn => ?_⟩
  have hi := peak N (by omega)
  have lo := guarantee N (by omega)
  rw [card,dim] at lo
  rw [max]
  exact ⟨le_antisymm ((upper d N).1.trans hi) lo,le_antisymm hi (lo.trans (upper d N).1)⟩

#print axioms stabilization
end Graviterra.Cost
