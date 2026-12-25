module
public import TetraStereo.Proof

@[expose] public section
/-!
# Graviterra · Recovering a score closure from tie-free tables

A strict refinement uses the original probes. One family must work on every
positive prefix up to the given horizon. The union below is evaluated on each
set separately; no further closure step is taken.
-/
noncomputable section
namespace Graviterra.Resolution
open Finset Replication.FiniteBudget Graviterra.Scores
open scoped Classical
variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s t : V → D → ℕ}

def Refines (s t : V → D → ℕ) (T : ℕ) : Prop :=
  ∀ x : Word D T, Function.Injective (fun i => score (t i) x.val) ∧
    ∀ i j, score (s i) x.val < score (s j) x.val →
      score (t i) x.val < score (t j) x.val

def Resolves (s : V → D → ℕ) (T r : ℕ) : Prop :=
  ∃ t : Fin r → V → D → ℕ, (∀ a, Refines s (t a) T) ∧
    ∀ n, 1 ≤ n → n ≤ T → ∀ A i,
      i ∈ closedBy s n A ↔ ∃ a, i ∈ closedBy (t a) n A

omit [Fintype V] in
theorem decrease (s : V → D → ℕ) {n m : ℕ} (h : n ≤ m) (A : Set V) :
    closedBy s m A ⊆ closedBy s n A :=
  fun _ hi x => hi ⟨x.val,x.property.1,x.property.2.trans h⟩

omit [Fintype V] in
theorem subset_of_refines (ht : Refines s t T) (hn : n ≤ T) (A : Set V) :
    closedBy t n A ⊆ closedBy s n A := by
  intro i hi x
  obtain ⟨j,hj,h⟩ := hi x
  refine ⟨j,hj,le_of_not_gt ?_⟩
  exact fun bad => (not_lt_of_ge h) ((ht ⟨x.val,x.property.1,x.property.2.trans hn⟩).2 j i bad)

omit [Fintype V] in
theorem anti_of_refines (ht : Refines s t T) (hn : n ≤ T) : anti t n :=
  strict_anti t n (fun x => (ht ⟨x.val,x.property.1,x.property.2.trans hn⟩).1)

/-- A bounded priority can be imposed on every tie before the final separation. -/
theorem prioritize (s : V → D → ℕ) (T : ℕ) (b : V → ℕ) :
    ∃ t, Refines s t T ∧ ∀ x : Word D T, ∀ i j,
      score (s i) x.val ≤ score (s j) x.val → b i < b j →
      score (t i) x.val < score (t j) x.val := by
  let k := T * (univ.sup b) + 1
  let u (i : V) (d : D) := s i d * k + b i
  have eq (x : Word D T) (i) :
      score (u i) x.val = score (s i) x.val * k + cost x.val * b i := by
    simp only [u,score,cost,mul_add,← mul_assoc,sum_add_distrib,sum_mul]
  obtain ⟨t,ht⟩ := refine_order u T
  refine ⟨t,fun x => ⟨(ht x).1,?_⟩,?_⟩
  · intro i j hij
    apply (ht x).2
    rw [eq,eq]
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at h
    have hmax : cost x.val * b i < k :=
      Nat.lt_succ_of_le (Nat.mul_le_mul x.property.2 (Finset.le_sup (f := b) (mem_univ i)))
    omega
  · intro x i j hij hb
    apply (ht x).2
    rw [eq,eq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right k hij)
      (Nat.mul_lt_mul_of_pos_left hb x.property.1)

/-- Only the labels needed to witness each addition must outrank its root in ties. -/
theorem via_priorities (c : V → Fin r) (b : Fin r → V → ℕ)
    (enough : ∀ n, 1 ≤ n → n ≤ T → ∀ A i, i ∉ A → i ∈ closedBy s n A →
      ∀ x : Word D n, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val ∧
        b (c i) i < b (c i) j) : Resolves s T r := by
  choose t ht using fun a => prioritize s T (b a)
  refine ⟨t,fun a => (ht a).1,?_⟩
  intro n hn hT A i
  constructor
  · intro hi
    refine ⟨c i,fun x => ?_⟩
    by_cases ha : i ∈ A
    · exact ⟨i,ha,le_rfl⟩
    obtain ⟨j,hj,hs,hb⟩ := enough n hn hT A i ha hi x
    exact ⟨j,hj,le_of_lt ((ht (c i)).2 ⟨x.val,x.property.1,x.property.2.trans hT⟩ i j hs hb)⟩
  · rintro ⟨a,ha⟩
    exact subset_of_refines (ht a).1 hT A ha

theorem label_bound (s : V → D → ℕ) (T : ℕ) : Resolves s T (Fintype.card V) := by
  let c := Fintype.equivFin V
  apply via_priorities c (fun a i => if c i = a then 0 else 1)
  intro n _ _ A i hi hc x
  obtain ⟨j,hj,hs⟩ := hc x
  have hne : c j ≠ c i := fun he => hi (c.injective he ▸ hj)
  exact ⟨j,hj,hs,by simp [hne]⟩

end Graviterra.Resolution
end

