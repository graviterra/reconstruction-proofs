module
public import TetraStereo.Incidence

@[expose] public section

/-!
# Graviterra · Realizations with a distinguished intermediate level

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Each probe is a closed set Z. A label scores zero in Z, one in the next
closed set obtained by adjoining the designated label, and a freely chosen
positive value above this level.
-/

noncomputable section
namespace Graviterra.DelaySpectrum

open Graviterra.Scores Graviterra.Filtration Graviterra.Resolution
open scoped Classical

variable {V : Type} [Fintype V] {C : Set V → Set V}

abbrev Column (C : Set V → Set V) := {Z : Set V // C Z = Z}

def table (C : Set V → Set V) (i : V) (p : Column C → ℕ) (j : V) (Z : Column C) : ℕ :=
  if j ∈ Z.val then 0 else if j ∈ C (insert i Z.val) then 1 else p Z

omit [Fintype V] in
theorem table_self (cl : Closed C) (i : V) (p : Column C → ℕ) (Z : Column C) :
    table C i p i Z ≤ 1 := by
  have hi : i ∈ C (insert i Z.val) := cl.2.1 _ (Set.mem_insert _ _)
  unfold table
  rw [ite_eq_left hi]
  split <;> omega

omit [Fintype V] in
private theorem outside (cl : Closed C) {A Z : Set V} {j : V} (hj : j ∈ C A)
    (closed : C Z = Z) (out : j ∉ Z) : ∃ k ∈ A, k ∉ Z := by
  by_contra! h
  have sub : A ⊆ Z := fun k hk => h k hk
  have mem := cl.2.2.1 _ _ sub hj
  rw [closed] at mem
  exact out mem

theorem table_one (cl : Closed C) (i : V) (p : Column C → ℕ) (hp : ∀ Z, 1 ≤ p Z) :
    closedBy (table C i p) 1 = C := by
  funext A
  ext j
  constructor
  · intro force
    let Z : Column C := ⟨C A, cl.2.2.2 A⟩
    obtain ⟨k,hk,le⟩ := coordinate_of_forced force Z
    have mem : k ∈ Z.val := cl.2.1 A hk
    by_contra out
    have miss : j ∉ Z.val := out
    unfold table at le
    rw [ite_eq_right miss, ite_eq_left mem] at le
    have pos := hp Z
    split at le <;> omega
  · intro hj w
    obtain ⟨Z,eval⟩ := sole_probe (s := table C i p) w
    by_cases zj : j ∈ Z.val
    · obtain ⟨k,hk,_⟩ := outside cl hj cl.1 (Set.notMem_empty j)
      exact ⟨k,hk,by rw [eval,eval]; simp [table,zj]⟩
    by_cases cj : j ∈ C (insert i Z.val)
    · obtain ⟨k,hk,nk⟩ := outside cl hj Z.property zj
      refine ⟨k,hk,?_⟩
      rw [eval,eval]
      unfold table
      rw [ite_eq_right zj, ite_eq_left cj, ite_eq_right nk]
      split
      · exact le_rfl
      exact hp Z
    obtain ⟨k,hk,nk⟩ := outside cl hj (cl.2.2.2 _) cj
    have notZ : k ∉ Z.val := fun hz => nk (cl.2.1 _ (Set.mem_insert_of_mem i hz))
    exact ⟨k,hk,by rw [eval,eval]; simp [table,zj,cj,notZ,nk]⟩

omit [Fintype V] in
theorem unary_stable {D : Type} [Fintype D] (s : V → D → ℕ) (base : closedBy s 1 = C)
    (unary : ∀ A i, i ∈ C A → ∃ j ∈ A, i ∈ C {j}) (n : ℕ) (hn : 1 ≤ n) :
    closedBy s n = C := by
  funext A
  apply Set.Subset.antisymm
  · rw [← base]
    exact decrease s hn A
  · intro i hi
    obtain ⟨j,hj,one⟩ := unary A i hi
    rw [← base] at one
    exact monotone_scores s n (Set.singleton_subset_iff.mpr hj) (singleton_forever one n)

#print axioms table_one
#print axioms table_self
#print axioms unary_stable

end Graviterra.DelaySpectrum
end
