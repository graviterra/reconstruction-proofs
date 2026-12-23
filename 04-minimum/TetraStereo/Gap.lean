module
public import TetraStereo.Sweep
public import TetraStereo.Trim
public import TetraStereo.IntegralAttainment
public import TetraStereo.Spectrum

@[expose] public section
/-!
# Graviterra · Minimum cost with spare capacity, including all gaps
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
set_option maxHeartbeats 1400000

theorem fill_gaps (k p : ℕ) (large : Fintype.card D < k)
    (enough : threshold (Fintype.card D) k ≤ p) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel H Q ∧ Q.card ≤ p ∧
      ∀ a ∈ A, ∀ i, ∃ z : ℕ, a i = z := by
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  obtain ⟨hp,hk⟩ := (threshold_iff hd (by omega)).mp enough
  obtain ⟨n,hn,np,a,gp,V,spec,excess,B,sub,card,room⟩ := Sweep.sweep _ p k hd large hp hk
  obtain ⟨j,A,H,E,sz,data,strict,full,le,rat⟩ := Sweep.trim (by omega : 0 < k) hn.le a gp V spec excess sub card room
  have e : Fintype.card (Sweep.Rest j) = Fintype.card D := by
    unfold Sweep.Rest
    rw [Fintype.card_subtype_compl fun t : ↥B => t = j,Fintype.card_subtype_eq,Fintype.card_coe,card]
    omega
  obtain ⟨A',G,sz',ge,ha,rep,nn⟩ := whole_basis A H E data strict full rat
  exact transfer_whole e A' G E (sz'.trans sz) ge ha rep (le.trans np) nn

theorem spare_minimum [DecidableEq D] {k m : ℕ} (positive : 0 < k) (spare : k < m) :
    IsLeast {n | ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ Determines H m E ∧ E.card = n}
      (k + threshold (Fintype.card D) k) := by
  rcases le_or_gt k (Fintype.card D) with h|h
  · exact spare_minima positive h spare
  have low (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ))
      (card : A.card = k) (data : covers H Set.univ A)
      (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (ok : Determines H m E) :
      k + threshold (Fintype.card D) k ≤ E.card := by
    obtain ⟨B,_,full,le⟩ := lower (card.trans_lt spare) data ha ok
    obtain ⟨Q,sub,ess⟩ := reduce full
    have cost := (bounds data ha ess).1
    rw [card] at cost
    have := card_le_card sub
    omega
  constructor
  · obtain ⟨A,H,Q,card,data,strict,full,le,_⟩ := fill_gaps _ _ h le_rfl
    obtain ⟨E,ub,det⟩ := Graviterra.Facets.upper (card.trans_lt spare) data strict full
    have := low A H E card data strict det
    exact ⟨A,H,E,card,data,strict,det,by omega⟩
  rintro n ⟨A,H,E,card,data,ha,ok,rfl⟩
  exact low A H E card data ha ok


theorem integer_panel (k : ℕ) (hk : 0 < k) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      CompletePanel H E ∧ E.card ≤ threshold (Fintype.card D) k ∧
      ∀ a ∈ A, ∀ i, ∃ z : ℕ, a i = z := by
  rcases lt_or_ge (Fintype.card D) k with big|small
  · exact fill_gaps _ _ big le_rfl
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Finset D)) (by simpa using small)
  obtain ⟨H,E,data,ha,full,cap⟩ := sharp_example S (card_pos.mp (hk.trans_eq size.symm))
  have inj : Function.Injective (point (D:=D)) := by
    intro j i h
    by_contra e
    simpa [point,e] using congrFun h j
  have card := (card_image_of_injective S inj).trans size
  have rat : ∀ a ∈ S.image point, ∀ j, ∃ q : ℚ, a j = q := by
    intro a h j
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨if j = i then -1 else 0,by by_cases e : j = i <;> simp [point,e]⟩
  obtain ⟨A,G,eq,ge,strict,rep,nn⟩ := whole_basis _ _ _ data ha full rat
  refine ⟨A,G,E,eq.trans card,ge,strict,rep,cap.trans ?_,nn⟩
  rw [size]
  split
  · rw [show k = 1 by omega,threshold_one]
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  exact ((threshold_iff hd (by omega : 2 ≤ k)).mp le_rfl).1

theorem integer_minimum [DecidableEq D] {k m : ℕ} (positive : 0 < k) (spare : k < m) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      (∀ a ∈ A, ∀ i, ∃ z : ℕ, a i = z) ∧
      {S | Facet H S}.ncard = threshold (Fintype.card D) k ∧
      IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t}
        (k + threshold (Fintype.card D) k) := by
  obtain ⟨A,H,Q,card,data,ha,full,le,nn⟩ := integer_panel (D:=D) k positive
  obtain ⟨B,sub,rep⟩ := reduce full
  have lo := (bounds data ha rep).1
  rw [card] at lo
  have := card_le_card sub
  refine ⟨A,H,card,data,ha,nn,(finite_facets data rep).2.trans (by omega),?_⟩
  have all := spare_minimum (D:=D) positive spare
  constructor
  · obtain ⟨E,ub,ok⟩ := Graviterra.Facets.upper (card.trans_lt spare) data ha full
    have h := all.2 (show E.card ∈ _ from ⟨A,H,E,card,data,ha,ok,rfl⟩)
    exact ⟨E,ok,by omega⟩
  rintro n ⟨E,det,rfl⟩
  exact all.2 ⟨A,H,E,card,data,ha,det,rfl⟩

#print axioms integer_minimum
#print axioms fill_gaps
#print axioms spare_minimum
end Graviterra.Facets
end
