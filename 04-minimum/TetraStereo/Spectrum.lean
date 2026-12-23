module
public import TetraStereo.Words
public import TetraStereo.Minimum
public import TetraStereo.Polar
public import TetraStereo.Polytope
public import TetraStereo.Roots
public import TetraStereo.Sign

@[expose] public section
/-!
# Graviterra · Two-sided bounds on facet counts and spare-capacity panels
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
set_option maxHeartbeats 1000000

theorem bounds (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (rep : Essential H E) :
    threshold (Fintype.card D) A.card ≤ E.card ∧
      E.card+1 ≤ F (Fintype.card D) (A.card + Fintype.card D) := by
  refine ⟨?_,polar_upper data rep LinearBound.real_bound⟩
  obtain ⟨a,h,_⟩ := data.2 0 trivial
  have pos : 0 < A.card := card_pos.mpr ⟨a,h⟩
  have minimal := basic_cost data ha rep.1
  split at minimal
  · rwa [show A.card = 1 by omega,threshold_one]
  have eq : P H = {x : D → ℝ | ∀ w ∈ E, eval x w ≤ H w} :=
    Set.Subset.antisymm (fun _ hx w _ => hx w) (fun _ hx => rep.1 _ hx)
  have v := vertices data ha
  rw [eq] at v
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  exact (threshold_iff hd (by omega)).mpr
    ⟨minimal,Ties.word_bound H E A (by omega) (le_of_eq v.symm)⟩

theorem facet_interval (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (normals : ∀ S, Facet H S → ∃ p, S = Cut H p) :
    threshold (Fintype.card D) A.card ≤ {S | Facet H S}.ncard ∧
      {S | Facet H S}.ncard + 1 ≤ F (Fintype.card D) (A.card + Fintype.card D) := by
  obtain ⟨Q,hQ⟩ := (panel_iff_normals data).mpr normals
  obtain ⟨B,_,rep⟩ := reduce hQ
  rw [(finite_facets data rep).2]
  exact bounds data ha rep

theorem panel_interval [DecidableEq D] {m n : ℕ} (spare : A.card < m)
    (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (least : IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t} n) :
    A.card + threshold (Fintype.card D) A.card ≤ n ∧
      n + 1 ≤ A.card + F (Fintype.card D) (A.card + Fintype.card D) := by
  obtain ⟨E,hE,e⟩ := least.1
  obtain ⟨B,_,full,le⟩ := lower spare data ha hE
  obtain ⟨Q,sub,rep⟩ := reduce full
  obtain ⟨lo,hi⟩ := bounds data ha rep
  obtain ⟨W,bw,ok⟩ := Graviterra.Facets.upper spare data ha rep.1
  have := least.2 (show W.card ∈ _ from ⟨W,ok,rfl⟩)
  have := card_le_card sub
  omega

#print axioms panel_interval
#print axioms facet_interval
end Graviterra.Facets
end

