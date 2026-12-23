module
public import TetraStereo.Config

@[expose] public section
/-!
# Graviterra · Reverse implication of the parity criterion
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A minimal nonempty finite family closed under some allowed midpoint at
every state lies in every supporting half-space of the digit set. In
particular this argument needs no bound on the number of supporting forms.
-/

noncomputable section
namespace Graviterra.Criterion
open Finset
open scoped Classical
open Replication.FiniteBudget
variable {I J : Type} [Fintype J]

private theorem trapped (A : Set (J → ℕ)) (S : Finset (J → ℕ)) (ne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ p ∈ A, ∃ y ∈ S, ∀ j, y j + y j = x j + p j) :
    ∃ x ∈ S, Hull A x := by
  let closed := fun T : Finset (J → ℕ) =>
    T.Nonempty ∧ ∀ x ∈ T, ∃ p ∈ A, ∃ y ∈ T, ∀ j, y j + y j = x j + p j
  let family := S.powerset.filter closed
  have fam : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), ne, step⟩
  obtain ⟨T,hT,minT⟩ := exists_min_image family card ⟨S,fam⟩
  obtain ⟨inc,nT,nextT⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp inc
  obtain ⟨x,hx⟩ := nT
  refine ⟨x,sub hx,?_⟩
  intro f b support
  let U := T.filter (fun z => b ≤ total f z)
  have nonempty : U.Nonempty := by
    obtain ⟨z,hz,maxz⟩ := exists_max_image T (total f) ⟨x,hx⟩
    obtain ⟨p,hp,y,hy,e⟩ := nextT z hz
    have eq := double_total f e
    have := support p hp
    have := maxz y hy
    exact ⟨z,mem_filter.mpr ⟨hz,by linarith⟩⟩
  have su : U ⊆ T := filter_subset _ _
  have member : U ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans su sub), nonempty, ?_⟩
    intro z hz
    obtain ⟨p,hp,y,hy,e⟩ := nextT z (su hz)
    have eq := double_total f e
    have := (mem_filter.mp hz).2
    have := support p hp
    exact ⟨p,hp,y,mem_filter.mpr ⟨hy,by linarith⟩,e⟩
  have eq := eq_of_subset_of_card_le su (minT U member)
  have : x ∈ U := eq.symm ▸ hx
  exact (mem_filter.mp this).2

/-- Strict wins at costs below the nominated exit are impossible. -/
theorem noEarlier {N : ℕ} {w : I → J → ℕ} {q : J → ℕ} {g : I → J → ℝ}
    (budget : ∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) (later : N < cost q)
    (parity : ∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p)
    (hull : ∀ x, Hull (D w q) x → x ∈ D w q)
    (zero : ∀ i, total (g i) (w i) = 0)
    (positive : ∀ i j, i ≠ j → 0 < total (g i) (w j))
    (exit : ∀ i, 0 < total (g i) q) :
    ∀ x, 0 < cost x → cost x < cost q → ¬ ∀ i, 0 < total (g i) x := by
  intro x px cx strict
  let W := (univ : Finset (Word J (cost q - 1))).image (fun z => z.val)
  let S := W.filter fun z => ∀ i, 0 < total (g i) z
  have feasible (z) : z ∈ W ↔ 0 < cost z ∧ cost z < cost q := by
    constructor
    · intro hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      have := u.property
      omega
    · intro h
      exact mem_image.mpr ⟨⟨z,by omega⟩,mem_univ _,rfl⟩
  have ne : S.Nonempty := ⟨x,mem_filter.mpr ⟨(feasible x).mpr ⟨px,cx⟩,strict⟩⟩
  have move : ∀ z ∈ S, ∃ p ∈ D w q, ∃ y ∈ S, ∀ j, y j + y j = z j + p j := by
    intro z hz
    obtain ⟨p,hp,eq⟩ := parity (oddSet z)
    have bound : cost p ≤ cost q := by
      rcases hp with rfl|rfl|⟨i,rfl⟩
      · simp [cost]
      · exact le_rfl
      · exact (budget i).2.trans later.le
    have nonneg (i) : 0 ≤ total (g i) p := by
      rcases hp with rfl|rfl|⟨k,rfl⟩
      · simp [total]
      · exact (exit i).le
      by_cases e : i = k
      · rw [← e, zero]
      · exact (positive i k e).le
    let y := fun j => (z j + p j) / 2
    have twice (j) : y j + y j = z j + p j := by
      have par : j ∈ oddSet p ↔ j ∈ oddSet z := by rw [eq]
      simp only [oddSet,mem_filter,mem_univ,true_and] at par
      dsimp [y]
      omega
    have cost_y : y ∈ W := by
      have := double_cost twice
      have := (feasible z).mp (mem_filter.mp hz).1
      exact (feasible y).mpr (by omega)
    refine ⟨p,hp,y,mem_filter.mpr ⟨cost_y,?_⟩,twice⟩
    intro i
    have pos : 0 < total (g i) z := (mem_filter.mp hz).2 i
    linarith [nonneg i,double_total (g i) twice]
  obtain ⟨z,hz,h⟩ := trapped (D w q) S ne move
  have prop := (feasible z).mp (mem_filter.mp hz).1
  rcases hull _ h with e|e|⟨i,e⟩
  · simp [e,cost] at prop
  · rw [e] at prop
    omega
  have pos : 0 < total (g i) z := (mem_filter.mp hz).2 i
  rw [e,zero] at pos
  exact lt_irrefl _ pos

/-- A geometric configuration realizes a critical family
whose first simultaneous strict win occurs at the cost of q. -/
theorem reverse {N : ℕ} {w : I → J → ℕ} {q : J → ℕ} (h : Config N w q) :
    ∃ v : I → J → ℝ, Critical N v ∧ ExitBy (cost q) v := by
  obtain ⟨budget,later,parity,hull,g,zero,positive,exit⟩ := h
  refine ⟨g,⟨?_,fun i => ⟨w i,(budget i).1,(budget i).2,fun j e => positive j i e⟩⟩,
    q,by omega,le_rfl,exit⟩
  intro x px cx
  exact noEarlier budget later parity hull zero positive exit x px (cx.trans_lt later)

#print axioms reverse
end Graviterra.Criterion
