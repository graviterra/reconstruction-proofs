module
public import TetraStereo.Natural
@[expose] public section
noncomputable section
namespace Graviterra.Scores
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}
/-!
# Graviterra · Strict priorities and closure of an observation
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

def closedBy (s : I → D → ℕ) (m : ℕ) (A : Set I) : Set I :=
  {i | ∀ x : Word D m, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val}

def anti (s : I → D → ℕ) (m : ℕ) : Prop :=
  ∀ A i j, i ∉ closedBy s m A → j ∉ closedBy s m A →
    i ∈ closedBy s m (insert j A) → j ∈ closedBy s m (insert i A) → i = j

theorem refine_order (s : I → D → ℕ) (T : ℕ) :
    ∃ t : I → D → ℕ, ∀ x : Word D T,
      Function.Injective (fun i => score (t i) x.val) ∧
      ∀ i j, score (s i) x.val < score (s j) x.val →
        score (t i) x.val < score (t j) x.val := by
  let k := Fintype.card I * T + 1
  let b (i : I) := (Fintype.equivFin I i).val
  let t (i : I) (d : D) := s i d * k + b i
  refine ⟨t,fun x => ?_⟩
  have eq (i) : score (t i) x.val = score (s i) x.val * k + cost x.val * b i := by
    simp only [t,score,cost,mul_add,← mul_assoc,sum_add_distrib,sum_mul]
  have bound (i) : cost x.val * b i < k := by
    have u : b i < Fintype.card I := (Fintype.equivFin I i).isLt
    have h := Nat.mul_le_mul u.le x.property.2
    rw [Nat.mul_comm]
    exact Nat.lt_succ_of_le h
  have strict (i j) (lt : score (s i) x.val < score (s j) x.val) :
      score (t i) x.val < score (t j) x.val := by
    rw [eq,eq]
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    have := bound i
    omega
  refine ⟨?_,strict⟩
  intro i j h
  change score (t i) x.val = score (t j) x.val at h
  rcases lt_trichotomy (score (s i) x.val) (score (s j) x.val) with l|e|l
  · exact ((strict i j l).ne h).elim
  · rw [eq,eq,e] at h
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left x.property.1 (Nat.add_left_cancel h)
  exact ((strict j i l).ne h.symm).elim

omit [Fintype I] in
theorem strict_anti (s : I → D → ℕ) (m : ℕ)
    (inj : ∀ x : Word D m, Function.Injective (fun i => score (s i) x.val)) :
    anti s m := by
  intro A i j ni _ fromj fromi
  by_contra ne
  apply ni
  intro x
  obtain ⟨l,hl,e⟩ := fromj x
  rcases hl with rfl|hl
  · obtain ⟨k,hk,u⟩ := fromi x
    rcases hk with rfl|hk
    · exact (ne (inj x (le_antisymm e u))).elim
    exact ⟨k,hk,e.trans u⟩
  exact ⟨l,hl,e⟩

theorem all_prefixes (g : I → D → ℝ) (base : Premise N g)
    (exit : ∃ q, cost q = N+1 ∧ ∀ i, 0 < total (g i) q) :
    ∃ t : Option I → D → ℕ,
      (∀ x : Word D (N+1), Function.Injective (fun a => score (t a) x.val)) ∧
      (∀ x : Word D N, ∃ i, score (t none) x.val < score (t (some i)) x.val) ∧
      (∀ i, ∃ x : Word D N, score (t none) x.val < score (t (some i)) x.val ∧
          ∀ j, j ≠ i → score (t (some j)) x.val < score (t none) x.val) ∧
      (∀ q, cost q = N+1 → (∀ i, 0 < total (g i) q) →
          ∀ i, score (t (some i)) q < score (t none) q) ∧
      (∀ m, N < m → ∀ A, closedBy t m A = A) ∧ ∀ m, anti t m := by
  obtain ⟨r,s,a,b,c⟩ := realize g base
  obtain ⟨t,h⟩ := refine_order (fun i : Option I => i.elim r s) (N+1)
  have block (x : Word D N) : ∃ i, score (t none) x.val < score (t (some i)) x.val := by
    obtain ⟨i,e⟩ := a x
    exact ⟨i,(h ⟨x.val,x.property.1,x.property.2.trans (Nat.le_succ _)⟩).2 none (some i) e⟩
  have priv (i) : ∃ x : Word D N, score (t none) x.val < score (t (some i)) x.val ∧
      ∀ j, j ≠ i → score (t (some j)) x.val < score (t none) x.val := by
    obtain ⟨x,u,v⟩ := b i
    have ord := (h ⟨x.val,x.property.1,x.property.2.trans (Nat.le_succ _)⟩).2
    exact ⟨x,ord none (some i) u,fun j ne => ord (some j) none (v j ne)⟩
  have win (q) (sz : cost q = N+1) (pos : ∀ i, 0 < total (g i) q) (i) :
      score (t (some i)) q < score (t none) q :=
    (h ⟨q,by omega,sz.le⟩).2 (some i) none (c q sz pos i)
  have iden (m) (lt : N < m) (A) : closedBy t m A = A := by
    obtain ⟨q,sz,p⟩ := exit
    ext i
    constructor
    · intro y
      cases i with
      | none =>
        obtain ⟨_|j,hj,e⟩ := y ⟨q,by omega,by omega⟩
        · exact hj
        exact ((win q sz p j).not_ge e).elim
      | some i =>
        obtain ⟨x,u,v⟩ := priv i
        obtain ⟨_|j,hj,e⟩ := y ⟨x.val,x.property.1,x.property.2.trans lt.le⟩
        · exact (u.not_ge e).elim
        by_cases ne : j = i
        · exact ne ▸ hj
        exact (((v j ne).trans u).not_ge e).elim
    exact fun mem _ => ⟨i,mem,le_rfl⟩
  refine ⟨t,fun x => (h x).1,block,priv,win,iden,?_⟩
  intro m
  by_cases lt : N < m
  · intro A i j ni _ e _
    rw [iden m lt] at ni e
    exact e.resolve_right ni
  apply strict_anti
  intro x
  exact (h ⟨x.val,x.property.1,x.property.2.trans (by omega)⟩).1

#print axioms all_prefixes
end Graviterra.Scores
end
