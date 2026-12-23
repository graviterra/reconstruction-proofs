module
public import TetraStereo.Incident
public import TetraStereo.Primal
@[expose] public section
/-! Graviterra · An exposed top edge cannot join the top to the origin.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Adapter
open Finset Graviterra.Criterion
open Replication.FiniteBudget
open scoped Classical
set_option maxHeartbeats 1200000
variable {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}


/-- No simple-top or rank assumption is needed. A form exposing just the
top and origin would be strictly positive on every contact. The same
strict inequality survives parity descent of a sum of two contacts. -/
theorem no_origin (r : Geometric N w q) : ¬ TopEdge w q 0 := by
  rintro ⟨_,_,f,zeroF,strict⟩
  obtain ⟨budget,later,parity,hull,g,zero,positive,exit⟩ := primal_iff.mpr r
  have hz : counts (0 : Fin 4 → ℕ) = 0 := by ext i;simp [counts]
  rw [hz,map_zero] at zeroF
  have posF (i) : 0 < f (counts (w i)) := by
    have ne₁ : w i ≠ 0 := by
      intro e
      have := (budget i).1
      simp [e,cost] at this
    have ne₂ : w i ≠ q := by
      intro e
      exact ((budget i).2.trans_lt later).ne (congrArg cost e)
    exact zeroF.trans_lt (strict _ (Or.inr (Or.inr ⟨i,rfl⟩)) ne₁ ne₂)
  let x := w 0 + w 1
  let M := max (cost x) (cost q)
  let W := (univ : Finset (Word (Fin 4) M)).image (fun z => z.val)
  let S := W.filter fun z => (∀ i, 0 < total (g i) z) ∧ 0 < f (counts z)
  have feasible (z) : z ∈ W ↔ 0 < cost z ∧ cost z ≤ M := by
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      exact u.property
    · intro h
      exact mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩
  have pos (z : Fin 4 → ℕ) (h : ∀ i, 0 < total (g i) z) : 0 < cost z := by
    by_contra! neg
    have hl (i) : z i ≤ cost z := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have eq : z = 0 := funext fun i => Nat.eq_zero_of_le_zero ((hl i).trans neg)
    have := h 0
    simp [eq,total] at this
  have win (i) : 0 < total (g i) x := by
    have t : total (g i) x = total (g i) (w 0) + total (g i) (w 1) := by
      simp [x,total,add_mul,sum_add_distrib]
    rw [t]
    by_cases a : i = 0
    · subst i; rw [zero,zero_add]; exact positive _ _ (by decide)
    by_cases b : i = 1
    · subst i; rw [zero,add_zero]; exact positive _ _ a
    exact add_pos (positive _ _ a) (positive _ _ b)
  have fx : 0 < f (counts x) := by
    rw [show counts x = counts (w 0) + counts (w 1) by ext j;simp [counts,x],map_add]
    exact add_pos (posF _) (posF _)
  have hx : x ∈ S := mem_filter.mpr ⟨(feasible x).mpr ⟨pos x win,le_max_left _ _⟩,win,fx⟩
  let U := (finD w q).toFinset.image counts
  have move : ∀ z ∈ S.image counts, ∃ p ∈ U, ∃ y ∈ S.image counts, y+y=z+p := by
    intro v hv
    obtain ⟨z,hzs,rfl⟩ := mem_image.mp hv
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
      by_cases a : i = k
      · subst k; exact (zero i).ge
      exact (positive _ _ a).le
    have fp : 0 ≤ f (counts p) := by
      rcases hp with rfl|rfl|⟨k,rfl⟩
      · simp [hz]
      · exact zeroF.le
      exact (posF k).le
    let y := fun j => (z j+p j)/2
    have twice (k) : y k + y k = z k + p k := by
      have par : k ∈ oddSet p ↔ k ∈ oddSet z := by rw [eq]
      simp only [oddSet,mem_filter,mem_univ,true_and] at par
      dsimp [y];omega
    obtain ⟨hzW,zpos,zlow⟩ := mem_filter.mp hzs
    have yp (i) : 0 < total (g i) y := by
      linarith [zpos i,nonneg i,double_total (g i) twice]
    have cost_y : y ∈ W := by
      have := double_cost twice
      have := (feasible z).mp hzW
      have : cost q ≤ M := le_max_right _ _
      exact (feasible y).mpr ⟨pos y yp,by omega⟩
    have em : counts y + counts y = counts z + counts p := by
      funext k
      simp only [Pi.add_apply,counts]
      exact_mod_cast twice k
    refine ⟨counts p,mem_image.mpr ⟨p,by simpa using hp,rfl⟩,counts y,
      mem_image.mpr ⟨y,mem_filter.mpr ⟨cost_y,yp,?_⟩,rfl⟩,em⟩
    have a := congrArg f em
    rw [map_add,map_add] at a
    linarith
  obtain ⟨v,hv,t⟩ := Height.trapped U (S.image counts) ⟨_,mem_image_of_mem _ hx⟩ move
  obtain ⟨z,hzs,rfl⟩ := mem_image.mp hv
  have hh : Hull (D w q) z := by
    intro a b sup
    apply t (evalF a) b
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact sup p (by simpa using hp)
  obtain ⟨_,zpos,zlow⟩ := mem_filter.mp hzs
  rcases hull _ hh with rfl|rfl|⟨i,rfl⟩
  · simp [hz] at zlow
  · exact zlow.ne zeroF
  exact (zpos i).ne (zero i).symm

#print axioms no_origin

end Graviterra.Adapter
