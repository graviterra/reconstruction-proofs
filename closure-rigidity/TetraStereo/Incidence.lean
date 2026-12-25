module
public import TetraStereo.Network
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
/-!
# Graviterra · The least number of probes for a neighborhood closure

A simple graph without isolated vertices needs one probe per undirected
edge. Its binary incidence table suffices. In any realization each edge
occurs as the exact set of top labels on a probe.
-/
noncomputable section
namespace Graviterra.Resolution
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration
open Graviterra.Saturation (neighborhood neighborhood_K)
open scoped Classical
variable {V D : Type} [Fintype V] [Fintype D] {s : V → D → ℕ} {G : V → V → Prop}

/-- An unordered pair of adjacent vertices, with no choice of orientation. -/
abbrev Edge (G : V → V → Prop) :=
  {e : Finset V // ∃ i j, G i j ∧ e = {i, j}}

def incidence (G : V → V → Prop) (i : V) (e : Edge G) : ℕ :=
  if i ∈ e.val then 1 else 0

omit [Fintype V] in
theorem sole_probe (w : Word D 1) :
    ∃ d : D, ∀ i : V, score (s i) w.val = s i d := by
  have hcost : ∑ d, w.val d = 1 := Nat.le_antisymm w.property.2 w.property.1
  have hne : ∃ d, w.val d ≠ 0 := by
    by_contra! h
    simp [h] at hcost
  obtain ⟨d, hd⟩ := hne
  have sum := Finset.add_sum_erase _ w.val (Finset.mem_univ d)
  have single (a : D) (ha : a ≠ d) : w.val a = 0 := by
    have h : w.val a ≤ ∑ b ∈ univ.erase d, w.val b :=
      single_le_sum (f := w.val) (fun _ _ => Nat.zero_le _) (by simp [ha])
    omega
  have one : w.val d = 1 := by omega
  refine ⟨d, fun i => ?_⟩
  unfold score
  rw [sum_eq_single_of_mem d (mem_univ d), one, one_mul]
  intro a _ ha
  rw [single a ha, zero_mul]


omit [Fintype V] in
theorem incidence_binary (G : V → V → Prop) (i : V) (e : Edge G) :
    incidence G i e = 0 ∨ incidence G i e = 1 := by
  unfold incidence
  split <;> simp

/-- The binary incidence table realizes the specified closure at cost one. -/
theorem incidence_realizes (sym : ∀ ⦃i j⦄, G i j → G j i)
    (full : ∀ i, ∃ j, G i j) :
    closedBy (incidence G) 1 = neighborhood G := by
  funext A
  ext i
  constructor
  · intro hi
    by_cases h : i ∈ A
    · exact Or.inl h
    right
    intro j edge
    let d : Edge G := ⟨{i, j}, i, j, edge, rfl⟩
    obtain ⟨k, hk, le⟩ := coordinate_of_forced hi d
    have ne : k ≠ i := fun eq => h (eq ▸ hk)
    by_contra hj
    have nj : k ≠ j := fun eq => hj (eq ▸ hk)
    simp [incidence, d, ne, nj] at le
  · rintro (hi | all) w
    · exact ⟨i, hi, le_rfl⟩
    obtain ⟨e, he⟩ := sole_probe (s := incidence G) w
    by_cases mem : i ∈ e.val
    · obtain ⟨j, hj, hm⟩ : ∃ j, G i j ∧ j ∈ e.val := by
        obtain ⟨x, y, xy, hx⟩ := e.property
        rw [hx] at mem ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at mem
        rcases mem with rfl | rfl
        · exact ⟨y, xy, by simp⟩
        · exact ⟨x, sym xy, by simp⟩
      exact ⟨j, all j hj, by rw [he, he]; simp [incidence, mem, hm]⟩
    · obtain ⟨j, hj⟩ := full i
      exact ⟨j, all j hj, by rw [he, he]; simp [incidence, mem]⟩


/-- The pair of endpoints is the entire set of maximizers on the probe. -/
def TopPair (s : V → D → ℕ) (e : Edge G) (d : D) : Prop :=
  ∀ i, i ∈ e.val ↔ ∀ j, s j d ≤ s i d

omit [Fintype V] in
/-- Every realization has distinct probes representing all edges. -/
theorem edge_probes (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i) :
    ∃ f : Edge G → D, Function.Injective f ∧ ∀ e, TopPair s e (f e) := by
  have pick (e : Edge G) : ∃ d, TopPair s e d := by
    obtain ⟨i, j, edge, pair⟩ := e.property
    have facts : Graviterra.Saturation.K (closedBy s 1) i j := by
      rw [base, neighborhood_K sym irr]
      exact edge
    obtain ⟨w, hi, lt⟩ := private_pair (s := s) (i := i) (j := j)
      (m := 1) facts.2.2.1 facts.2.2.2.1
    have hj : score (s i) w.val ≤ score (s j) w.val := by
      obtain ⟨a, ha, le⟩ := facts.2.1 w
      by_cases h : a = j
      · exact h ▸ le
      exact ((lt a ha h).not_ge le).elim
    obtain ⟨d, eval⟩ := sole_probe (s := s) w
    refine ⟨d, ?_⟩
    intro k
    rw [pair, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro mem l
      rw [← eval l, ← eval k]
      rcases mem with rfl | rfl
      · exact hi l
      · exact (hi l).trans hj
    · intro best
      by_cases ki : k = i
      · exact Or.inl ki
      right
      by_contra kj
      have h := lt k ki kj
      rw [eval, eval] at h
      exact h.not_ge (best i)
  let f := fun e => Classical.choose (pick e)
  have spec (e : Edge G) : TopPair s e (f e) := Classical.choose_spec (pick e)
  refine ⟨f, ?_, spec⟩
  intro e b eq
  apply Subtype.ext
  ext i
  rw [spec e i, spec b i, eq]

/-- The incidence construction is optimal even among arbitrary natural scores. -/
theorem probe_minimum (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i) :
    Fintype.card (Edge G) ≤ Fintype.card D := by
  obtain ⟨f, inj, _⟩ := edge_probes base sym irr
  exact Fintype.card_le_of_injective f inj


omit [Fintype V] in
/-- Probe-by-probe characterization of every realization. Every edge has an
exact witness, and no vertex strictly outperforms all its neighbors. -/
theorem incidence_iff (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i) :
    closedBy s 1 = neighborhood G ↔
      (∀ e : Edge G, ∃ d, TopPair s e d) ∧
      ∀ i d, ∃ j, G i j ∧ s i d ≤ s j d := by
  constructor
  · intro base
    obtain ⟨f, _, h⟩ := edge_probes base sym irr
    refine ⟨fun e => ⟨f e, h e⟩, ?_⟩
    intro i d
    have hi : i ∈ closedBy s 1 {j | G i j} := by
      rw [base]
      exact Or.inr (fun _ edge => edge)
    exact coordinate_of_forced hi d
  · rintro ⟨pick, cover⟩
    funext A
    ext i
    constructor
    · intro force
      by_cases ha : i ∈ A
      · exact Or.inl ha
      right
      intro j edge
      let e : Edge G := ⟨{i, j}, i, j, edge, rfl⟩
      obtain ⟨d, hd⟩ := pick e
      obtain ⟨k, hk, le⟩ := coordinate_of_forced force d
      have best := (hd i).mp (by simp [e])
      have mem := (hd k).mpr (fun l => (best l).trans le)
      have ne : k ≠ i := fun h => ha (h ▸ hk)
      have eq : k = j := by simpa [e, ne] using mem
      exact eq ▸ hk
    · rintro (hi | all) w
      · exact ⟨i, hi, le_rfl⟩
      obtain ⟨d, eval⟩ := sole_probe (s := s) w
      obtain ⟨j, edge, le⟩ := cover i d
      exact ⟨j, all j edge, by rw [eval, eval]; exact le⟩

/-- At equality, the top sets determine a bijection between edges and probes. -/
theorem minimal_top_pairs (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (eq : Fintype.card (Edge G) = Fintype.card D) :
    ∃ f : Edge G ≃ D, ∀ e, TopPair s e (f e) := by
  obtain ⟨f, inj, h⟩ := edge_probes base sym irr
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, eq⟩), h⟩

#print axioms incidence_realizes
#print axioms edge_probes
#print axioms probe_minimum
#print axioms incidence_iff
#print axioms minimal_top_pairs

end Graviterra.Resolution
end
