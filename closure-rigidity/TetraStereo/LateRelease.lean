module
public import TetraStereo.WordOrder

@[expose] public section
/-!
# Graviterra · Eventual release without a uniform deadline
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The labels are 0 (x), 1 (the target) and 2 (y). The two columns are
(0,1,1) and (N,1,0). Holding the first closure fixed, every N ≥ 2
gives a first strict win at N+1. There is no permanent obstruction.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration

def lateScores (N : ℕ) (a : Fin 3) (d : Bool) : ℕ :=
  if d then if a = 0 then N else if a = 1 then 1 else 0
  else if a = 0 then 0 else 1

def lateBase (A : Set (Fin 3)) : Set (Fin 3) :=
  {a | (a = 0 ∧ 0 ∈ A) ∨ (a = 1 ∧ (1 ∈ A ∨ (0 ∈ A ∧ 2 ∈ A))) ∨
    (a = 2 ∧ (1 ∈ A ∨ 2 ∈ A))}

theorem late_one {N : ℕ} (hN : 2 ≤ N) : closedBy (lateScores N) 1 = lateBase := by
  rw [← sumRule_nat]
  funext A
  ext i
  rw [atBudget_one]
  fin_cases i <;>
    simp [onLetter,sumRule,lateScores,lateBase,Fin.exists_fin_succ] <;> grind

theorem late_closed : Closed lateBase := by
  rw [← late_one (N := 2) le_rfl, ← sumRule_nat]
  exact (pareto_sum _).closed le_rfl

theorem late_cover : Covers lateBase 1 {0,2} 2 := by
  refine ⟨fun p => if p = 0 then {0} else {2},?_,?_⟩
  · intro p
    fin_cases p <;> simp [lateBase]
  · rintro a (rfl | ha)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa using ha⟩

theorem late_unobstructed : ¬ Obstructed lateBase 1 {0,2} := by
  rintro ⟨B,sub,⟨a,ha⟩,block⟩
  by_cases mem : 0 ∈ B
  · apply block {0} (by simp [lateBase]) _ 0 mem (by simp)
    intro b hb
    rcases sub hb with rfl | h
    · simp [lateBase]
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp [lateBase]
  · have two : ∀ b ∈ B, b = 2 := by
      intro b hb
      rcases sub hb with rfl | h
      · exact (mem hb).elim
      exact Set.mem_singleton_iff.mp h
    apply block {2} (by simp [lateBase]) _ a ha (two a ha)
    intro b hb
    simp [two b hb, lateBase]

theorem late_incompatible (n : ℕ) : ¬ Compatible lateBase 1 {0,2} n := by
  rintro ⟨X,miss,cover,hull⟩
  obtain ⟨p,hp⟩ := cover 2 (by simp)
  have x : 0 ∈ X p := by simpa [lateBase] using hull p (show (0 : Fin 3) ∈ ({0,2} : Set _) by simp)
  exact miss p (by simp [lateBase,x,hp])

theorem lateRelease :
    ∃ (C : Set (Fin 3) → Set (Fin 3)) (i : Fin 3) (A : Set (Fin 3)),
      Closed C ∧ Covers C i A 2 ∧ ¬ Obstructed C i A ∧ ∀ n, ¬ Compatible C i A n :=
  ⟨lateBase,1,{0,2},late_closed,late_cover,late_unobstructed,late_incompatible⟩

#print axioms lateRelease
#print axioms late_one

/-- For budget n, the target beats both rivals exactly when n ≥ N+1. -/
theorem late_exact (N n : ℕ) : 1 ∉ closedBy (lateScores N) n {0,2} ↔ N+1 ≤ n := by
  constructor
  · intro h
    simp only [closedBy,Set.mem_ofPred_eq,not_forall,not_exists,not_and,not_le] at h
    obtain ⟨w,hw⟩ := h
    have hx := hw 0 (by simp)
    have hy := hw 2 (by simp)
    have hn := w.property.2
    simp [score,cost,lateScores] at hx hy hn
    have b : 1 ≤ w.val true := by omega
    have mul := Nat.mul_le_mul_right N b
    omega
  · intro hn h
    let w (d : Bool) := if d then 1 else N
    have costw : cost w = N + 1 := by simp [cost,w,add_comm]
    obtain ⟨a,ha,le⟩ := h ⟨w,by omega,by omega⟩
    change score (lateScores N 1) w ≤ score (lateScores N a) w at le
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;>
      simp [score,lateScores,w] at le

#print axioms late_exact

end Graviterra.Rigidity
end
