module
public import TetraStereo.Natural
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Graviterra · Every new uniform frequency can win together
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget Graviterra.Scores
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

lemma boost_family (x : Word D N) (f : D → ℝ) (s : Finset (Finset D)) :
    ∃ g : D → ℝ, total g x.val = total f x.val ∧
      (∀ A ∈ s, A.card = N+1 → 0 < total g (indicator A)) ∧
      ∀ u, total f u ≤ total g u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,rfl,by simp,fun _ => le_rfl⟩
  | @insert A s _ ih =>
    obtain ⟨g,e,wins,ge⟩ := ih
    by_cases ha : A.card = N+1
    · have eq : supp (indicator A) = A := by
        ext i; rw [supp,mem_filter]; by_cases hi : i ∈ A <;> simp [indicator,hi]
      obtain ⟨h,e',pos,ge'⟩ := boost x g (indicator A) (by rw [eq,ha]; omega)
      refine ⟨h,e'.trans e,?_,fun u => (ge u).trans (ge' u)⟩
      intro B hB hcard
      rcases mem_insert.mp hB with rfl|hB
      · exact pos
      exact (wins _ hB hcard).trans_le (ge' _)
    refine ⟨g,e,?_,ge⟩
    intro B hB hcard
    rcases mem_insert.mp hB with rfl|hB
    · exact (ha hcard).elim
    exact wins _ hB hcard

/-- A blocking row for each old word is raised outside that word's support.
Discard redundant rows. Private witnesses force the new list to cover all tags. -/
theorem simultaneous_extension (g : I → D → ℝ) (p : Premise N g) :
    ∃ (K : Type) (_ : Fintype K) (f : K → D → ℝ), Fintype.card I ≤ Fintype.card K ∧
      Premise N f ∧ ∀ A : Finset D, A.card = N+1 → ∀ k, 0 < total (f k) (indicator A) := by
  choose v win using p.2
  choose tag no using p.1
  choose u e yes le using fun x : Word D N => boost_family x (g (tag x)) univ
  let blocked := fun s : Finset (Word D N) => ∀ x : Word D N, ∃ z ∈ s, total (u z) x.val ≤ 0
  let pool := univ.powerset.filter blocked
  have hn : univ ∈ pool := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),fun x => ⟨x,mem_univ _,(e x).trans_le (no x)⟩⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image pool card ⟨_,hn⟩
  have cover := (mem_filter.mp hA).2
  have sur : Function.Surjective (fun a : A => tag a.val) := by
    intro i
    obtain ⟨z,hz,h⟩ := cover (v i)
    exact ⟨⟨z,hz⟩,Classical.byContradiction fun n => h.not_gt ((win i _ n).trans_le (le z _))⟩
  refine ⟨A,inferInstance,fun a => u a.val,Fintype.card_le_of_surjective _ sur,⟨?_,?_⟩,
    fun B hB a => yes a.val B (mem_univ _) hB⟩
  · intro x
    obtain ⟨z,hz,h⟩ := cover x
    exact ⟨⟨z,hz⟩,h⟩
  intro a
  by_contra! bad
  have mem : A.erase a.val ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro x
    obtain ⟨z,ne,h⟩ := bad x
    exact ⟨z.val,mem_erase.mpr ⟨fun he => ne (Subtype.ext he),z.property⟩,h⟩
  exact (card_erase_lt_of_mem a.property).not_ge (hmin _ mem)

theorem maximum_attained (d N : ℕ) :
    ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
      Fintype.card D = d ∧ Fintype.card I = H d N ∧ Premise N g := by
  apply Nat.sSup_mem (s := {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Premise N g})
  · by_cases hn : Nonempty (Word (Fin d) N)
    · obtain ⟨x⟩ := hn
      refine ⟨1,Unit,Fin d,inferInstance,inferInstance,fun _ _ => 0,Fintype.card_fin d,
        Fintype.card_unit,fun _ => ⟨(),by simp [total]⟩,fun i => ⟨x,?_⟩⟩
      exact fun j h => (h (Subsingleton.elim j i)).elim
    exact ⟨0,Empty,Fin d,inferInstance,inferInstance,fun _ _ => 0,Fintype.card_fin d,
      Fintype.card_empty,fun x => (hn ⟨x⟩).elim,fun i => nomatch i⟩
  refine ⟨P d N,?_⟩
  rintro n ⟨I,D,_,_,u,rfl,rfl,p⟩
  exact budget u p

/-- An extremal premise admits one common natural score table with a private
strict win for every rival and all support-(N+1) uniform words won by the root. -/
theorem simultaneous_natural (d N : ℕ) (h : N < d) :
    J d N = H d N ∧
    ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (r : D → ℕ) (s : I → D → ℕ),
      Fintype.card D = d ∧ Fintype.card I = H d N ∧
      (∀ w : Word D N, ∃ i, score r w.val < score (s i) w.val) ∧
      (∀ i, ∃ w : Word D N, score r w.val < score (s i) w.val ∧
        ∀ j, j ≠ i → score (s j) w.val < score r w.val) ∧
      ∀ A : Finset D, A.card = N+1 → ∀ i, score (s i) (indicator A) < score r (indicator A) := by
  refine ⟨early d N h,?_⟩
  obtain ⟨I,D,_,_,g,rfl,hI,p⟩ := maximum_attained d N
  obtain ⟨K,_,f,hK,hp,yes⟩ := simultaneous_extension g p
  obtain ⟨r,s,no,own,win⟩ := realize f hp
  exact ⟨K,D,inferInstance,inferInstance,r,s,rfl,le_antisymm (le_H f hp) (hI ▸ hK),
    no,own,fun A ha => win _ ((cost_ind A).trans ha) (yes A ha)⟩

/- With one probe, one cheap blocked word rules out every future win. -/
omit [Fintype I] in
theorem single_probe_permanent (hd : Fintype.card D = 1) (hN : 0 < N) (g : I → D → ℝ)
    (blocked : ∀ w : Word D N, ∃ i, total (g i) w.val ≤ 0) :
    ∃ i, ∀ q : D → ℕ, total (g i) q ≤ 0 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hu := univ_eq_singleton_of_card_one a hd
  let w : Word D N := ⟨fun _ => 1,by simp [cost,hu],by simpa [cost,hu] using (show 1 ≤ N by omega)⟩
  obtain ⟨i,hi⟩ := blocked w
  have h : g i a ≤ 0 := by simpa [w,total,hu] using hi
  refine ⟨i,fun q => ?_⟩
  rw [total,hu,sum_singleton]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h

theorem single_probe_exact (N : ℕ) (hN : 0 < N) :
    H 1 N = 1 ∧ J 1 N = 0 ∧
      ∀ (I D : Type) [Fintype D] (g : I → D → ℝ), Fintype.card D = 1 → ¬Exits N g := by
  have no : ∀ (I D : Type) [Fintype D] (g : I → D → ℝ), Fintype.card D = 1 → ¬Exits N g := by
    intro I D _ g hd p
    obtain ⟨i,hi⟩ := single_probe_permanent hd hN g p.1
    obtain ⟨q,_,win⟩ := p.2.2
    exact (hi q).not_gt (win i)
  refine ⟨le_antisymm ?_ ?_,Nat.eq_zero_of_le_zero ?_,no⟩
  · exact (upper 1 N).2.trans (by simp [P,min_eq_right (show 1 ≤ N by omega)])
  · let g : Unit → Unit → ℝ := fun _ _ => 0
    have p : Premise N g := by
      refine ⟨fun _ => ⟨(),by simp [g,total]⟩,fun i => ⟨⟨fun _ => 1,by simp [cost],
        by simpa [cost] using (show 1 ≤ N by omega)⟩,fun j hj => (hj (Subsingleton.elim j i)).elim⟩⟩
    simpa using le_H g p
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,hd,_,p⟩
  exact (no I D g hd p).elim

end Graviterra.Uniform
end
