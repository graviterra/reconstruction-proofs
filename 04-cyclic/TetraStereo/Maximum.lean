module
public import TetraStereo.Inclusion
public import TetraStereo.Whole

@[expose] public section
/-!
# Graviterra · The maximum finite cost with spare capacity
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic Graviterra.Facets.Polar
open scoped Classical
set_option maxHeartbeats 1000000

theorem integral_max (D : Type) [Fintype D] [Nontrivial D] [DecidableEq D] {k m : ℕ}
    (positive : 0 < k) (spare : k < m) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      (∀ a ∈ A, ∀ j, 0 < a j ∧ ∃ n : ℕ, a j = n) ∧
      IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t}
        (k + F (Fintype.card D) (k + Fintype.card D) - 1) := by
  obtain ⟨A,H,V,small,below,data,size,sub,realized,whole⟩ := attain_integral D k positive
  obtain ⟨card,strict⟩ := mandatory small data size sub
  refine ⟨A,H,card,data,strict,fun a h j => ⟨below a h j,whole a h j⟩,?_⟩
  have room := card.trans_lt spare
  have z : ∀ a ∈ A, ∀ j, (0 : D → ℝ) j < a j := below
  have chooseWord (v : V) : ∃ p, v.val ≠ 0 → v.val = scaled H 0 p := by
    by_cases h : v.val = 0
    · exact ⟨0,fun ne => (ne h).elim⟩
    obtain ⟨p,_,e⟩ := realized _ v.property h
    exact ⟨p,fun _ => e⟩
  choose w hw using chooseWord
  let Q := univ.image w
  have full : CompletePanel H Q := by
    apply enclose data z
    intro v hv
    by_cases h : v = 0
    · exact Or.inl h
    have mem := (saturate small size sub).2 hv
    exact Or.inr ⟨w ⟨v,mem⟩,mem_image_of_mem _ (mem_univ _),(hw ⟨v,mem⟩ h).symm⟩
  obtain ⟨B,_,rep⟩ := reduce full
  have all : V ⊆ insert 0 (B.image (scaled H 0)) := by
    intro v hv
    rw [mem_insert,mem_image]
    rcases needed_below data rep.1 z (sub hv) with rfl|⟨p,hp,_,eq⟩
    · exact Or.inl rfl
    exact Or.inr ⟨p,hp,eq.symm⟩
  have lo := (card_le_card all).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have hi := (bounds data strict rep).2
  rw [card] at hi
  have exactCost := fun n => facet_cost room data strict ⟨B,rep.1⟩ n
  have fac := (finite_facets data rep).2
  constructor
  · obtain ⟨E,le,det⟩ := Graviterra.Facets.upper room data strict rep.1
    have := (exactCost E.card).mp ⟨E,le_rfl,det⟩
    exact ⟨E,det,by omega⟩
  rintro t ⟨E,det,rfl⟩
  have := (exactCost E.card).mp ⟨E,le_rfl,det⟩
  omega

theorem spare_maximum (D : Type) [Fintype D] [Nontrivial D] [DecidableEq D] {k m : ℕ}
    (positive : 0 < k) (spare : k < m) :
    IsGreatest {n | ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t} n}
      (k + F (Fintype.card D) (k + Fintype.card D) - 1) := by
  obtain ⟨A,H,e,data,strict,_,least⟩ := integral_max D positive spare
  refine ⟨⟨A,H,e,data,strict,least⟩,?_⟩
  rintro t ⟨B,G,card,covers,wins,minimum⟩
  have h := (panel_interval (card.trans_lt spare) covers wins minimum).2
  rw [card] at h
  omega

theorem hundred_profiles :
    ∃ (A : Finset (Fin 4 → ℝ)) (H : (Fin 4 → ℕ) → ℝ),
      A.card = 100 ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      (∀ a ∈ A, ∀ j, 0 < a j ∧ ∃ n : ℕ, a j = n) ∧
      IsLeast {t | ∃ E : Finset (Fin 4 → ℕ), Determines H 101 E ∧ E.card = t} 5351 := by
  have h := integral_max (Fin 4) (show 0 < 100 by decide) (show 100 < 101 by decide)
  have e : 100 + F 4 (100+4) - 1 = 5351 := by
    have := four_count (show 4 ≤ 100+4 by decide)
    omega
  rwa [Fintype.card_fin,e] at h

theorem spare_plane {k m : ℕ} (pos : 0 < k) (room : k < m) :
    IsLeast {n | ∃ (A : Finset (Fin 2 → ℝ)) (H : (Fin 2 → ℕ) → ℝ) (E : Finset (Fin 2 → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ Determines H m E ∧ E.card = n}
      (2*k+1) := by
  obtain ⟨A,H,h,data,ha,_,least⟩ := integral_max (Fin 2) pos room
  obtain ⟨E,ok,eq⟩ := least.1
  rw [Fintype.card_fin,planar_count (by omega)] at eq
  refine ⟨⟨A,H,E,h,data,ha,ok,by omega⟩,?_⟩
  rintro t ⟨B,G,Q,hB,gen,strict,rep,rfl⟩
  obtain ⟨U,_,full,low⟩ := lower (hB.trans_lt room) gen strict rep
  obtain ⟨W,sub,ess⟩ := reduce full
  have cost := (bounds gen strict ess).1
  rw [Fintype.card_fin,hB,planar pos] at cost
  have := card_le_card sub
  omega

#print axioms spare_plane
#print axioms spare_maximum
#print axioms hundred_profiles
end Graviterra.Facets
end
