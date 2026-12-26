module
public import TetraStereo.DiscountTheorem
public import Mathlib.Logic.Equiv.Fintype

@[expose] public noncomputable section
/-! Graviterra · Continuing-pair placement with arbitrary rational stage rewards. -/
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]

/-- A single sequence of discounted saddles, exactly as in stochastic_degree. -/
def Sample (g : I → J → ℚ) (q : Matrix I J ℚ) (w : I → J → ℚ) (α : ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧
  ∃ (d v : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J),
    (∀ n, 0 < d n ∧ d n ≤ 1) ∧ Tendsto d atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 α) ∧
    (∀ n j, 0 ≤ ∑ i, valueMatrix g q w (d n) (v n) i j * (x n).p i) ∧
    (∀ n i, (∑ j, valueMatrix g q w (d n) (v n) i j * (y n).p j) ≤ 0)

abbrev cells (q : Matrix I J ℚ) := {z : I × J // q z.1 z.2 ≠ 1}

def usedRows (q : Matrix I J ℚ) := univ.image (fun z : cells q => z.val.1)
def usedCols (q : Matrix I J ℚ) := univ.image (fun z : cells q => z.val.2)

variable {g w : I → J → ℚ} {q : Matrix I J ℚ} {α : ℝ}

theorem rank_support (q : Matrix I J ℚ) : (Matrix.of fun i j => 1-q i j).rank ≤
    min (usedRows q).card (usedCols q).card := by
  let Z := Matrix.of fun i j => 1-q i j
  apply le_min
  · apply Z.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i h
    ext j
    change 1 - q i j = 0
    apply sub_eq_zero.mpr
    by_contra ne
    exact h (mem_image.mpr ⟨⟨(i,j),Ne.symm ne⟩,mem_univ _,rfl⟩)
  · rw [← Z.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro j h
    ext i
    change 1 - q i j = 0
    apply sub_eq_zero.mpr
    by_contra ne
    exact h (mem_image.mpr ⟨⟨(i,j),Ne.symm ne⟩,mem_univ _,rfl⟩)

theorem Sample.count (h : Sample g q w α) :
    (minpoly ℚ α).natDegree ≤ 1 + min (usedRows q).card (usedCols q).card ∧
    (minpoly ℚ α).natDegree ≤ 1 + Fintype.card (cells q) := by
  obtain ⟨hq,d,v,x,y,hd,hd0,hv,hc,hr⟩ := h
  have z := (stochastic_degree g q w hq d v x y hd hd0 α hv hc hr).2.2.2.2
  have le := z.trans (Nat.add_le_add_left (rank_support q) 1)
  exact ⟨le,le.trans (Nat.add_le_add_left ((min_le_left _ _).trans
    (card_image_le.trans card_univ.le)) 1)⟩

/-- Any support of minimum size must be a partial matching. -/
theorem Sample.placement (h : Sample g q w α)
    (eq : Fintype.card (cells q) + 1 = (minpoly ℚ α).natDegree) :
    Function.Injective (fun z : cells q => z.val.1) ∧
    Function.Injective (fun z : cells q => z.val.2) := by
  have cnt := h.count.1
  have h₁ : (usedRows q).card = (univ : Finset (cells q)).card := by
    refine le_antisymm card_image_le ?_
    rw [card_univ];omega
  have h₂ : (usedCols q).card = (univ : Finset (cells q)).card := by
    refine le_antisymm card_image_le ?_
    rw [card_univ];omega
  constructor
  · exact fun _ _ e => (card_image_iff.mp h₁) (mem_univ _) (mem_univ _) e
  · exact fun _ _ e => (card_image_iff.mp h₂) (mem_univ _) (mem_univ _) e

/-- Independent permutations align any two minimum continuation supports
at fixed dimensions and common degree. For binary absorption probabilities
this identifies the entire deterministic mask. -/
theorem Sample.align {g' w' : I → J → ℚ} {q' : Matrix I J ℚ} {β : ℝ}
    (h : Sample g q w α) (h' : Sample g' q' w' β)
    (eq : Fintype.card (cells q) + 1 = (minpoly ℚ α).natDegree)
    (eq' : Fintype.card (cells q') + 1 = (minpoly ℚ β).natDegree)
    (d : (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree) :
    ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm J), ∀ i j, q i j ≠ 1 ↔ q' (σ i) (τ j) ≠ 1 := by
  let e : cells q ≃ cells q' := Fintype.equivOfCardEq (by omega)
  obtain ⟨hr,hc⟩ := h.placement eq
  obtain ⟨hr',hc'⟩ := h'.placement eq'
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair _ _ hr (hr'.comp e.injective)
  obtain ⟨τ,ht⟩ := Equiv.Perm.exists_extending_pair _ _ hc (hc'.comp e.injective)
  refine ⟨σ,τ,fun i j => ⟨?_,?_⟩⟩
  · intro hij
    let z : cells q := ⟨(i,j),hij⟩
    have a : σ i = (e z).val.1 := hs z
    have b : τ j = (e z).val.2 := ht z
    rw [a,b]
    exact (e z).property
  · intro hij
    obtain ⟨z,hz⟩ := e.surjective ⟨(σ i,τ j),hij⟩
    have a : z.val.1 = i := σ.injective ((hs z).trans
      (congrArg (fun w : cells q' => w.val.1) hz))
    have b : z.val.2 = j := τ.injective ((ht z).trans
      (congrArg (fun w : cells q' => w.val.2) hz))
    rw [←a,←b]
    exact z.property

theorem Sample.binary_unique {g' w' : I → J → ℚ} {q' : Matrix I J ℚ} {β : ℝ}
    (h : Sample g q w α) (h' : Sample g' q' w' β)
    (binary : ∀ i j, q i j = 0 ∨ q i j = 1)
    (binary' : ∀ i j, q' i j = 0 ∨ q' i j = 1)
    (eq : Fintype.card (cells q) + 1 = (minpoly ℚ α).natDegree)
    (eq' : Fintype.card (cells q') + 1 = (minpoly ℚ β).natDegree)
    (d : (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree) :
    ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm J), ∀ i j, q i j = q' (σ i) (τ j) := by
  obtain ⟨σ,τ,align⟩ := h.align h' eq eq' d
  refine ⟨σ,τ,fun i j => ?_⟩
  have z := align i j
  rcases binary i j with e|e <;> rcases binary' (σ i) (τ j) with f|f <;> simp [e,f] at *

end Graviterra.Discount
