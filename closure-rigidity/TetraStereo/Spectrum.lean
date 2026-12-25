module
public import TetraStereo.Columns
public import TetraStereo.ConvexBase
public import TetraStereo.DelayTools

@[expose] public section
/-!
# Graviterra · The complete delay spectrum in a finite convex geometry

The same one-probe closure has realizations in which the same implication
survives forever or disappears at any prescribed later positive budget.
This holds for every witness of genuinely collective forcing.
-/
noncomputable section
namespace Graviterra.DelaySpectrum
open Graviterra.Scores Graviterra.Filtration Graviterra.Resolution
open scoped Classical

variable {V : Type} [Fintype V] {C : Set V → Set V} {i x : V} {A : Set V}

private theorem heavy (cl : Closed C) (ac : Anti C) (out : i ∉ A) (forced : i ∈ C A)
    (p : Column C → ℕ) (Z : Column C) (nz : table C i p i Z ≠ 0) :
    ∃ a ∈ A, table C i p a Z = p Z := by
  have miss : i ∉ C Z.val := by
    rw [Z.property]
    intro h
    exact nz (by simp [table,h])
  obtain ⟨a,ha,high⟩ := outside cl ac out forced miss
  have notZ : a ∉ Z.val := fun hz => high (cl.2.1 _ (Or.inr hz))
  exact ⟨a,ha,by simp [table,notZ,high]⟩

/-- One realization keeps every implication into the chosen root for all budgets. -/
theorem forever (cl : Closed C) (ac : Anti C) (i : V) :
    ∃ s : V → Column C → ℕ, closedBy s 1 = C ∧
      ∀ n, 1 ≤ n → ∀ A, i ∈ closedBy s n A ↔ i ∈ C A := by
  let p : Column C → ℕ := fun _ => Fintype.card V + 1
  have one := table_one cl i p (fun _ => Nat.succ_pos _)
  refine ⟨table C i p,one,?_⟩
  intro n hn B
  constructor
  · intro h
    have first := decrease _ hn B h
    rw [one] at first
    exact first
  · intro h
    by_cases mem : i ∈ B
    · exact fun _ => ⟨i,mem,le_rfl⟩
    have hB : B.Nonempty := by
      by_contra bad
      rw [Set.not_nonempty_iff_eq_empty.mp bad,cl.1] at h
      exact h
    apply permanent hB (table_self cl i p)
    intro Z nz
    obtain ⟨a,ha,eq⟩ := heavy cl ac mem h p Z nz
    exact ⟨a,ha,by rw [eq]; exact Nat.le_succ _⟩

/-- A single cheap column and a penalty k give the exact first win k+1. -/
theorem prescribed (cl : Closed C) (ac : Anti C) (w : Witness C i x A)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : V → Column C → ℕ, closedBy s 1 = C ∧
      i ∈ closedBy s k A ∧ i ∉ closedBy s (k+1) A := by
  let X : Column C := ⟨C (A \ {x}),cl.2.2.2 _⟩
  let Y : Column C := ⟨C {x},cl.2.2.2 _⟩
  let p (Z : Column C) := if Z = Y then 1 else k
  have pos (Z) : 1 ≤ p Z := by unfold p; split <;> omega
  have one := table_one cl i p pos
  have ix : i ∉ X.val := w.2.2.2.1
  have iy : i ∉ Y.val := w.2.2.2.2
  have self (Z : Column C) (hz : i ∉ Z.val) : table C i p i Z = 1 := by
    have h : i ∈ C (insert i Z.val) := cl.2.1 _ (Or.inl rfl)
    simp [table,hz,h]
  refine ⟨table C i p,one,?_,?_⟩
  · apply delay_lower Y (table_self cl i p)
    · apply coordinate_of_forced
      rw [one]
      exact w.2.2.1
    · intro Z ne nz
      obtain ⟨a,ha,h⟩ := heavy cl ac w.1 w.2.2.1 p Z nz
      exact ⟨a,ha,by simp [h,p,ne]⟩
  · apply delay_upper X Y (self X ix) (self Y iy)
    intro a ha
    by_cases e : a = x
    · subst a
      have inY : x ∈ Y.val := cl.2.1 _ rfl
      have z : table C i p x Y = 0 := by simp [table,inY]
      rw [z,mul_zero,add_zero]
      unfold table p
      split_ifs <;> omega
    · have inX : a ∈ X.val := cl.2.1 _ ⟨ha,e⟩
      have z : table C i p a X = 0 := by simp [table,inX]
      have le : table C i p a Y ≤ 1 := by simp [table,p]; split <;> simp
      rw [z,zero_add]
      simpa using Nat.mul_le_mul_left k le

/-- The witness and probe set are fixed before any horizon is chosen. -/
theorem spectrum (cl : Closed C) (ac : Anti C) (bad : ¬ Unary C) :
    ∃ i : V, ∃ A : Set V, i ∉ A ∧ i ∈ C A ∧
      (∃ s : V → Column C → ℕ, closedBy s 1 = C ∧ ∀ n, 1 ≤ n → i ∈ closedBy s n A) ∧
      ∀ k, 1 ≤ k → ∃ s : V → Column C → ℕ, closedBy s 1 = C ∧
        i ∈ closedBy s k A ∧ i ∉ closedBy s (k+1) A := by
  obtain ⟨i,x,A,w⟩ := nonunary_witness cl bad
  obtain ⟨s,base,stable⟩ := forever cl ac i
  exact ⟨i,A,w.1,w.2.2.1,⟨s,base,fun n hn => (stable n hn A).mpr w.2.2.1⟩,
    prescribed cl ac w⟩

def RigidAt (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ (D E : Type) [Fintype D] [Fintype E] (s : V → D → ℕ) (t : V → E → ℕ),
    closedBy s 1 = C → closedBy t 1 = C → closedBy s n = closedBy t n

/-- Two copies detect the entire rigidity dichotomy for convex geometries. -/
theorem rigidity (cl : Closed C) (ac : Anti C) :
    (RigidAt C 2 ↔ Unary C) ∧ (Unary C ↔ ∀ n, 1 ≤ n → RigidAt C n) := by
  have all : Unary C → ∀ n, 1 ≤ n → RigidAt C n := by
    intro u n hn D E _ _ s t hs ht
    exact (unary_stable s hs u n hn).trans (unary_stable t ht u n hn).symm
  have two : RigidAt C 2 → Unary C := by
    intro h
    by_contra bad
    obtain ⟨i,A,_,_,⟨s,hs,always⟩,delay⟩ := spectrum cl ac bad
    obtain ⟨t,ht,_,lost⟩ := delay 1 le_rfl
    have eq := h _ _ s t hs ht
    apply lost
    rw [← eq]
    exact always 2 (by decide)
  exact ⟨⟨two,fun h => all h 2 (by decide)⟩,⟨all,fun h => two (h 2 (by decide))⟩⟩

#print axioms forever
#print axioms spectrum
#print axioms rigidity
end Graviterra.DelaySpectrum
end
