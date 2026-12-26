module
public import TetraStereo.AsymptoticStage
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I]
open Poly Transfer.IntegralKernel

/-- For index j, only the decoded polynomial, its ordered real roots,
ordinary field operations and finite integer windows are required. -/
def StageLP (P N : J → Set I) (M j n : ℕ) (z : ℝ × (Unit → ℝ)) :=
  ∃ y : J → ℝ, (∀ k, 0 ≤ y k) ∧
    StageProfile P N (candidate_algebraic j) M z.1 n Set.univ y ∧ (∑ k, y k) ≤ z.2 ()

theorem stageLP_test (P N : J → Set I) (M j n : ℕ) :
    Test (plane ℚ⟮candidate j⟯) (StageLP P N M j n) := by
  let F := plane ℚ⟮candidate j⟯
  let f : (ℝ × (Unit → ℝ)) × (J → ℝ) → J → ℝ := Prod.snd
  have g : F.Is (fun z => z.1) := Forms.keep line_id
  have ht := test_stage P N (candidate_algebraic j) M n Set.univ (f:=f) F.coord (Forms.keep g)
  exact (ht.conj (Test.le (Forms.total (f:=f) F.coord)
    (Forms.keep ((line ℚ⟮candidate j⟯).coord ())))).elim

theorem stageLP_eq (P N : J → Set I) (M j n : ℕ) :
    StageLP P N M j n = Program P N (candidate j) M n Set.univ := by
  funext z
  simp only [StageLP,Program,stageProfile_iff]

/-- Enumerate the four natural indices with the last three bounded by M.
No trial run depends on the unknown threshold, charge count or coefficient. -/
def Stage (P N : J → Set I) (M j n T : ℕ) :=
  j ≤ M ∧ n ≤ M ∧ T ≤ M ∧ 0 < candidate j ∧ 0 < n ∧
  Run P N (candidate j) Set.univ n ∧ Cutoff P N (candidate j) M n Set.univ T ∧
  StageLP P N M j n (0,fun _ => (T:ℝ)-1)

theorem stage_iff (M j n T : ℕ) :
    Stage P N M j n T ↔ Trial P N candidate M j n T := by
  rw [Stage,stageLP_eq,Trial,Pass]
  tauto

/-- Effective search for THREE-LIMIT. Every sufficiently large stage
admits a passing test, and every passing test yields the true threshold
and an explicit finite LP family whose minimum is the leading constant. -/
theorem effective_search (hr : 0 < r) (dis : ∀ j, Disjoint (P j) (N j))
    (cut : ∀ t : ℝ, 0 ≤ t → ((∃ k, possibleAt P N t k) ↔ t < r)) :
    (∀ᶠ M : ℕ in atTop, ∃ j n T, Stage P N M j n T) ∧
    ∀ M j n T, Stage P N M j n T →
      candidate j = r ∧ IsAlgebraic ℚ r ∧ ∃ c,
        Leading P N r n c ∧
        Test (plane ℚ⟮r⟯) (StageLP P N M j n) ∧
        IsLeast {a : ℝ | StageLP P N M j n (0,fun _ => a)} c ∧
        IsLeast {a | ∃ y, Variational P N r n Set.univ y ∧ (∑ j, y j) = a} c := by
  rcases isEmpty_or_nonempty I with empty|ne
  · have ex : possibleAt P N r 0 := ⟨0,by simp,fun i => isEmptyElim i⟩
    exact ((lt_irrefl _) ((cut r hr.le).mp ⟨0,ex⟩)).elim
  have below (t : ℝ) (ht : 0 ≤ t) : Positive P N t ↔ t < r :=
    (integral_positive ht).symm.trans (cut t ht)
  rcases isEmpty_or_nonempty J with empty|inh
  · obtain ⟨x,_,win⟩ := (below 0 le_rfl).mpr hr
    obtain ⟨i⟩ := ne
    have h := win i
    simp at h
  constructor
  · simp only [stage_iff]
    exact trial_termination hr dis below candidate (fun a _ => candidate_onto a)
  intro M j n T pass
  obtain ⟨e,ha,c,h,_,lo,v⟩ := Trial.sound hr dis below ((stage_iff M j n T).mp pass)
  have test := stageLP_test P N M j n
  rw [e] at test
  refine ⟨e,ha,c,h,test,?_,v⟩
  rw [stageLP_eq,e]
  exact lo

end Graviterra.Capped.Peel
