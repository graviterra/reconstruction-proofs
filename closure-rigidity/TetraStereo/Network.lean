module
public import TetraStereo.Agreement
public import TetraStereo.Saturation

@[expose] public section
/-!
# Graviterra · Rigidity of neighborhood closures under additive composition

Only the closure measured at cost one is given. The numerical scores, their
gaps, and the number of probes may vary. The conclusions concern every such
realization, including the later closures and the common cost of resolving them.
-/
noncomputable section
namespace Graviterra.Resolution
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration
open Graviterra.Saturation (neighborhood Proper)
open scoped Classical
variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s : V → D → ℕ}
variable {G : V → V → Prop}

omit [Fintype V] in
/-- At budget one, each coordinate can be tested directly. -/
theorem coordinate_of_forced {i : V} {A : Set V} (h : i ∈ closedBy s 1 A) (d : D) :
    ∃ j ∈ A, s i d ≤ s j d := by
  let u (e : D) := if e = d then 1 else 0
  have hu : cost u = 1 := by simp [cost,u]
  obtain ⟨j,hj,hs⟩ := h ⟨u,by omega,by omega⟩
  exact ⟨j,hj,by simpa [score,u] using hs⟩

omit [Fintype V] in
theorem singleton_forever {i j : V} (h : i ∈ closedBy s 1 {j}) (n : ℕ) :
    i ∈ closedBy s n {j} := by
  intro x
  refine ⟨j,rfl,Finset.sum_le_sum ?_⟩
  intro d _
  obtain ⟨k,hk,hv⟩ := coordinate_of_forced h d
  obtain rfl : k = j := hk
  exact Nat.mul_le_mul_left _ hv

omit [Fintype V] in
/-- A missing pair gives a word on which the root beats all but its partner. -/
theorem private_pair {i j : V} {m : ℕ}
    (hjAct : Active (closedBy s m) j) (out : i ∉ closedBy s m {x | x ≠ i ∧ x ≠ j}) :
    ∃ w : Word D m, (∀ k, score (s k) w.val ≤ score (s i) w.val) ∧
      ∀ k, k ≠ i → k ≠ j → score (s k) w.val < score (s i) w.val := by
  unfold closedBy at out
  simp only [Set.mem_ofPred_eq,not_forall,not_exists,not_and,not_le] at out
  obtain ⟨x,hx⟩ := out
  refine ⟨x,?_,fun k hk hj => hx k ⟨hk,hj⟩⟩
  intro k
  by_cases he : k = i
  · subst k; exact le_rfl
  by_cases hj : k = j
  · subst k
    obtain ⟨a,ha,haj⟩ := hjAct x
    by_cases e : a = i
    · subst a; exact haj
    exact haj.trans (hx a ⟨e,ha⟩).le
  exact (hx k ⟨he,hj⟩).le

omit [Fintype V] in
/-- Two distinct partners at costs a and b expose i strictly by a+b. -/
theorem two_partners {i j k : V} {a b : ℕ} (ne : j ≠ k)
    (hj : Active (closedBy s a) j) (hk : Active (closedBy s b) k)
    (u : i ∉ closedBy s a {x | x ≠ i ∧ x ≠ j})
    (v : i ∉ closedBy s b {x | x ≠ i ∧ x ≠ k}) :
    ¬ Active (closedBy s (a+b)) i := by
  obtain ⟨x,hx,hxs⟩ := private_pair hj u
  obtain ⟨y,hy,hys⟩ := private_pair hk v
  have eq : cost (x.val + y.val) = cost x.val + cost y.val := by
    simp only [cost,Pi.add_apply,sum_add_distrib]
  have ex := x.property
  have ey := y.property
  intro hi
  obtain ⟨z,hz,h⟩ := hi ⟨x.val + y.val,by omega,by omega⟩
  have add (l : V) : score (s l) (x.val + y.val) = score (s l) x.val + score (s l) y.val := by
    simp only [score,Pi.add_apply,add_mul,sum_add_distrib]
  change score (s i) (x.val + y.val) ≤ score (s z) (x.val + y.val) at h
  rw [add,add] at h
  apply (not_lt_of_ge h)
  by_cases he : z = j
  · exact Nat.add_lt_add_of_le_of_lt (hx z) (hys z hz (he ▸ ne))
  exact Nat.add_lt_add_of_lt_of_le (hxs z hz he) (hy z)

omit [Fintype V] in
private theorem edge_facts (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    {i j : V} (h : G i j) :
    Graviterra.Saturation.K (closedBy s 1) i j := by
  rw [base,Graviterra.Saturation.neighborhood_K sym irr]
  exact h

omit [Fintype V] in
/-- At cost two only leaves may still be forced in their absence. -/
theorem neighborhood_law (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hn : 1 ≤ n) (A : Set V) (i : V) :
    i ∈ closedBy s n A ↔ i ∈ A ∨ ((∀ j, G i j → j ∈ A) ∧
        (n = 1 ∨ ∀ j k, G i j → G i k → j = k)) := by
  constructor
  · intro hi
    by_cases ha : i ∈ A
    · exact Or.inl ha
    have one := decrease s hn A hi
    rw [base] at one
    refine Or.inr ⟨Or.resolve_left one ha,?_⟩
    by_cases he : n = 1
    · exact Or.inl he
    right
    intro j k hj hk
    by_contra ne
    have pj := edge_facts base sym irr hj
    have pk := edge_facts base sym irr hk
    exact two_partners (s := s) (a := 1) (b := 1) ne pj.2.2.1 pk.2.2.1
      pj.2.2.2.1 pk.2.2.2.1 (active_of_forced ha (decrease s (by omega : 1+1 ≤ n) A hi))
  · rintro (hi | ⟨all,he | unique⟩)
    · exact fun _ => ⟨i,hi,le_rfl⟩
    · rw [he,base]
      exact Or.inr all
    · obtain ⟨j,hj⟩ := full i
      have one : i ∈ closedBy s 1 {j} := by
        rw [base]
        exact Or.inr (fun k hk => unique k j hk hj)
      exact monotone_scores s n (Set.singleton_subset_iff.mpr (all j hj)) (singleton_forever one n)

end Graviterra.Resolution
end

