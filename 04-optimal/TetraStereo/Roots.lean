module
public import TetraStereo.Cyclic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
/-!
# Graviterra · Counting alternating gaps on integer nodes
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
namespace Graviterra.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def blocks (d p b : ℕ) := ((range p).powersetCard d).filter
  (fun S => ∀ t ∈ range p, t ∉ S → (S.filter (t < ·)).card % 2 = b)

lemma entry {S : Finset ℕ} {d p b : ℕ} :
    S ∈ blocks d p b ↔ S ⊆ range p ∧ S.card = d ∧
      ∀ t ∈ range p, t ∉ S → (S.filter (t < ·)).card % 2 = b := by
  simp only [blocks,mem_filter,mem_powersetCard,and_assoc]

lemma rise (d p b : ℕ) :
    (blocks d p b).card ≤ (blocks (d+1) (p+1) ((b+1)%2)).card := by
  have miss (S) (h : S ∈ blocks d p b) : p ∉ S := fun hp =>
    (Nat.lt_irrefl p) (mem_range.mp ((entry.mp h).1 hp))
  have inj : Set.InjOn (insert p : Finset ℕ → Finset ℕ) ↑(blocks d p b) := by
    intro S hs T ht e
    simpa only [erase_insert (miss S hs),erase_insert (miss T ht)] using congrArg (·.erase p) e
  rw [←card_image_of_injOn inj]
  apply card_le_card
  intro V h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  obtain ⟨sub,c,ev⟩ := entry.mp hs
  refine entry.mpr ⟨?_,by rw [card_insert_of_notMem (miss S hs),c],?_⟩
  · rw [range_add_one]
    exact insert_subset_insert _ sub
  intro t ht n
  have lt : t < p := by
    have ne : t ≠ p := fun e => n (by rw [e];simp)
    have := mem_range.mp ht
    omega
  have u : t ∉ S := fun h => n (mem_insert_of_mem h)
  have v : p ∉ S.filter (t < ·) := fun h => miss S hs (mem_filter.mp h).1
  rw [filter_insert,ite_eq_left lt,card_insert_of_notMem v]
  have := ev t (mem_range.mpr lt) u
  omega

lemma two_more (d p : ℕ) :
    (blocks (d+2) (p+1) 0).card + (blocks d p 0).card ≤
      (blocks (d+2) (p+2) 0).card := by
  let X := blocks (d+2) (p+1) 0
  let Y := (blocks (d+1) (p+1) 1).image (insert (p+1))
  have upX : X ⊆ blocks (d+2) (p+2) 0 := by
    intro S h
    obtain ⟨s,c,e⟩ := entry.mp h
    refine entry.mpr ⟨s.trans (range_mono (by omega)),c,?_⟩
    intro t ht u
    by_cases lt : t < p+1
    · exact e t (mem_range.mpr lt) u
    have empty : S.filter (t < ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have le := mem_range.mp (s (mem_filter.mp hj).1)
      have := (mem_filter.mp hj).2
      omega
    simp [empty]
  have miss (S) (h : S ∈ blocks (d+1) (p+1) 1) : p+1 ∉ S := fun hp =>
    (Nat.lt_irrefl _) (mem_range.mp ((entry.mp h).1 hp))
  have upY : Y ⊆ blocks (d+2) (p+2) 0 := by
    intro V h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨sub,c,ev⟩ := entry.mp hs
    refine entry.mpr ⟨?_,by rw [card_insert_of_notMem (miss S hs),c],?_⟩
    · rw [range_add_one]
      exact insert_subset_insert _ sub
    intro t ht n
    have lt : t < p+1 := by
      have ne : t ≠ p+1 := fun e => n (by rw [e];simp)
      have := mem_range.mp ht
      omega
    have u : t ∉ S := fun h => n (mem_insert_of_mem h)
    have v : p+1 ∉ S.filter (t < ·) := fun h => miss S hs (mem_filter.mp h).1
    rw [filter_insert,ite_eq_left lt,card_insert_of_notMem v]
    have := ev t (mem_range.mpr lt) u
    omega
  have inj : Set.InjOn (insert (p+1) : Finset ℕ → Finset ℕ) ↑(blocks (d+1) (p+1) 1) := by
    intro S hs T ht e
    simpa only [erase_insert (miss S hs),erase_insert (miss T ht)] using congrArg (·.erase (p+1)) e
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro s hs hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (Nat.lt_irrefl _) (mem_range.mp ((entry.mp hs).1 (mem_insert_self ..)))
  have l := card_le_card (union_subset upX upY)
  rw [card_union_of_disjoint dis,show Y.card = _ from card_image_of_injOn inj] at l
  exact (Nat.add_le_add_left (rise d p 0) _).trans l

lemma initial {d p : ℕ} (hd : d ≤ p) : 1 ≤ (blocks d p 0).card := by
  apply card_pos.mpr
  refine ⟨range d,entry.mpr ⟨range_mono hd,card_range _,?_⟩⟩
  intro t _ n
  have e : (range d).filter (t < ·) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    simp only [mem_filter,mem_range] at hj n
    omega
  simp [e]

theorem even_count (d p : ℕ) (hd : d ≤ p) :
    (p - (d+1)/2).choose (d/2) ≤ (blocks d p 0).card := by
  induction p using Nat.strong_induction_on generalizing d with
  | ind p ih =>
    by_cases eq : d = p
    · subst p
      rw [show d-(d+1)/2 = d/2 by omega,Nat.choose_self]
      exact initial hd
    by_cases small : d < 2
    · rw [show d/2 = 0 by omega,Nat.choose_zero_right]
      exact initial hd
    obtain ⟨a,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, p = b+2 := ⟨p-2,by omega⟩
    have l := ih (b+1) (by omega) (a+2) (by omega)
    have r := ih b (by omega) a (by omega)
    rw [show b+2-(a+2+1)/2 = b-(a+1)/2+1 by omega,
        show (a+2)/2 = a/2+1 by omega,Nat.choose]
    rw [show b+1-(a+2+1)/2 = b-(a+1)/2 by omega,
        show (a+2)/2 = a/2+1 by omega] at l
    exact (Nat.add_le_add r l).trans (by rw [add_comm];exact two_more a b)


def admissible (d p : ℕ) := (blocks d p 0 ∪ blocks d p 1).erase (range d)

theorem alternating_count (d p : ℕ) (hd : 2 ≤ d) (hp : d < p) :
    F d p ≤ (blocks d p 0 ∪ blocks d p 1).card := by
  have dis : Disjoint (blocks d p 0) (blocks d p 1) := by
    apply disjoint_left.mpr
    intro S h g
    obtain ⟨_,size,ev⟩ := entry.mp h
    obtain ⟨t,ht,nt⟩ := not_subset.mp (show ¬range p ⊆ S from
      fun e => by have := card_le_card e; rw [card_range,size] at this;omega)
    have := ev t ht nt
    have := (entry.mp g).2.2 t ht nt
    omega
  rw [card_union_of_disjoint dis]
  have a := even_count d p hp.le
  have b := even_count (d-1) (p-1) (by omega)
  have m := rise (d-1) (p-1) 0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d),Nat.sub_add_cancel (by omega : 1 ≤ p)] at m
  have l := Nat.add_le_add a (b.trans m)
  apply le_trans _ l
  unfold F
  dsimp
  split
  · rw [show p-(d+1)/2 = p-d/2 by omega,
      show p-1-(d-1+1)/2 = p-d/2-1 by omega,show (d-1)/2 = d/2-1 by omega]
  rw [show p-(d+1)/2 = p-d/2-1 by omega,
      show p-1-(d-1+1)/2 = p-d/2-1 by omega,show (d-1)/2 = d/2 by omega,two_mul]

theorem patterns {I : Type} [Fintype I] (d p : ℕ) (hd : 2 ≤ d) (hp : d < p)
    (k : Fintype.card I + 1 ≤ F d p) :
    ∃ R : I → Finset ℕ, Function.Injective R ∧
      (∀ i, (R i).card = d) ∧ (∀ i, R i ⊆ range p) ∧
      (∀ i, R i ≠ range d) ∧
      ∀ i, ∀ a ∈ range p, a ∉ R i → ∀ b ∈ range p, b ∉ R i →
        ((R i).filter (a < ·)).card % 2 = ((R i).filter (b < ·)).card % 2 := by
  have ge : Fintype.card I ≤ Fintype.card (admissible d p) := by
    rw [Fintype.card_coe,admissible]
    have a := alternating_count d p hd hp
    by_cases h : range d ∈ blocks d p 0 ∪ blocks d p 1
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ge
  let R : I → Finset ℕ := fun i => (e i).val
  have h (i) : R i ≠ range d ∧ R i ∈ blocks d p 0 ∪ blocks d p 1 :=
    mem_erase.mp (e i).property
  have has (i) : ∃ c, R i ∈ blocks d p c := by
    rcases mem_union.mp (h i).2 with b|b <;> exact ⟨_,b⟩
  choose c hc using has
  refine ⟨R,Subtype.val_injective.comp e.injective,fun i => (entry.mp (hc i)).2.1,
    fun i => (entry.mp (hc i)).1,fun i => (h i).1,?_⟩
  intro i a ha na b hb nb
  have t := (entry.mp (hc i)).2.2
  exact (t a ha na).trans (t b hb nb).symm

#print axioms patterns
end
end Graviterra.Cyclic

