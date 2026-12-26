module
public import TetraStereo.RowOrdered

@[expose] public section
/-! Graviterra · A hub and any positive number of leaves form one charged layer. -/
noncomputable section
namespace Graviterra.Capped.Row
open Peel Finset Filter Topology
open scoped Classical


namespace Hub
variable {k : ℕ} {r : ℝ}

def P (k : ℕ) (j : Option (Fin k)) : Set (Option (Fin k)) := {j}
def N (k : ℕ) (j : Option (Fin k)) :=
  {i : Option (Fin k) | (i = none ∧ j ≠ none) ∨ (j = none ∧ i ≠ none)}

def w (r : ℝ) (i : Option (Fin k)) := if i = none then 1 else r

theorem separate (k : ℕ) (j : Option (Fin k)) : Disjoint (P k j) (N k j) := by
  apply Set.disjoint_left.mpr
  rintro i (eq : i = j)
  simp [eq,N]

theorem unmarked (k : ℕ) :
    ∃ C, Implements C (none : Option (Option (Fin k))) some (P k) (N k) := by
  apply no_markers _ _ (separate k)
  · intro i j h
    have eq : i = j := h rfl
    rw [eq]
  · intro i j d
    have h := Set.disjoint_left.mp d (show i ∈ P k i from rfl)
    cases i <;> cases j <;> simp [N] at h ⊢

theorem symm (i j : Option (Fin k)) :
    rowGap (P k) (N k) r i j = rowGap (P k) (N k) r j i := by
  cases i <;> cases j <;> simp [rowGap,P,N,eq_comm]

theorem kernel (e : (k:ℝ)*r^2=1) (i : Option (Fin k)) :
    score (P k) (N k) r (w r) i = 0 := by
  cases i with
  | none =>
    rw [score,Fintype.sum_option]
    simp [w,P,N,rowGap]
    linarith
  | some i =>
    rw [score,Fintype.sum_option,sum_eq_single i]
    · simp [w,P,N,rowGap]
    · intro j _ h
      simp [w,P,N,rowGap,Ne.symm h]
    · simp

theorem positive (hr : 0 < r) (i : Option (Fin k)) : 0 < w r i := by
  unfold w
  split <;> first | assumption | exact one_pos

theorem blocked_all (hr : 0 < r) (e : (k:ℝ)*r^2=1) :
    blocked (P k) (N k) r Set.univ = Set.univ := by
  ext i
  refine ⟨fun _ => trivial,fun _ => ⟨trivial,?_⟩⟩
  intro x ok
  have eq : (∑ j, w r j * score (P k) (N k) r x j) = 0 := by
    unfold score
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = x j * score (P k) (N k) r (w r) j := by
        rw [score,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [symm i j,mul_left_comm]
      _ = 0 := by rw [kernel e,mul_zero]
  have h := (sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (positive hr j).le (ok.2 j trivial)).mp eq i (mem_univ _)
  exact ((mul_eq_zero.mp h).resolve_left (positive hr i).ne').le

theorem charged_all (hr : 0 < r) (e : (k:ℝ)*r^2=1) :
    charged (P k) (N k) r Set.univ = Set.univ := by
  ext i
  exact ⟨fun _ => trivial,fun _ => ⟨trivial,w r,
    ⟨fun j => (positive hr j).le,fun j _ => (kernel e j).ge⟩,i,
    positive hr i,Or.inl rfl⟩⟩

theorem single (hr : 0 < r) (e : (k:ℝ)*r^2=1) :
    Run (P k) (N k) r Set.univ 1 := by
  apply Run.next
  · rw [blocked_all hr e]
    exact Set.univ_nonempty
  rw [blocked_all hr e,charged_all hr e]
  apply Run.stop
  ext i
  simp [blocked]

end Hub
end Graviterra.Capped.Row
