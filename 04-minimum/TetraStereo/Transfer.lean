module
public import TetraStereo.Attainment

/-!
# Graviterra · Transport of a complete panel along a coordinate bijection
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

@[expose] public section
noncomputable section
namespace Graviterra.Facets
open Finset Graviterra.Capacity
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {k p : ℕ}

theorem transfer (e : Fintype.card I = Fintype.card D)
    (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (E : Finset (I → ℕ))
    (size : V.card = k) (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E)
    (le : E.card ≤ p) :
    ∃ (A : Finset (D → ℝ)) (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)),
      A.card = k ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G Q ∧ Q.card ≤ p := by
  let σ := Fintype.equivOfCardEq e
  let f := fun x : I → ℝ => x ∘ σ.symm
  let h := fun w : I → ℕ => w ∘ σ.symm
  let A := V.image f
  let G := fun w : D → ℕ => H (w ∘ σ)
  let Q := E.image h
  have back (x : D → ℝ) : f (x ∘ σ) = x := by ext j;simp [f]
  have same (w) : h w ∘ σ = w := by ext j;simp [h]
  have inj : Function.Injective f := by
    intro x y t
    ext j
    simpa only [f,Function.comp_apply,Equiv.symm_apply_apply] using congrFun t (σ j)
  have val (x : I → ℝ) (w : D → ℕ) : eval (f x) w = eval x (w ∘ σ) := by
    unfold eval
    rw [← Equiv.sum_comp σ]
    simp [f]
  refine ⟨A,G,Q,(card_image_of_injective _ inj).trans size,⟨?_,?_⟩,?_,?_,card_image_le.trans le⟩
  · intro a m w _
    obtain ⟨x,mx,rfl⟩ := mem_image.mp m
    rw [val]
    exact data.1 x mx _ trivial
  · intro w _
    obtain ⟨x,mx,t⟩ := data.2 (w ∘ σ) trivial
    exact ⟨_,mem_image_of_mem f mx,(val x w).trans t⟩
  · intro a m
    obtain ⟨x,mx,rfl⟩ := mem_image.mp m
    obtain ⟨w,strict,plus⟩ := ha x mx
    refine ⟨h w,?_,fun j => plus (σ.symm j)⟩
    intro y my ne
    obtain ⟨v,mv,rfl⟩ := mem_image.mp my
    rw [val,val,same]
    exact strict v mv (fun t => ne (congrArg f t))
  intro x hx w
  have ok : ∀ v ∈ E, eval (x ∘ σ) v ≤ H v := by
    intro v mv
    have cap := hx (h v) (mem_image_of_mem h mv)
    unfold G at cap
    rw [← back x,val,same] at cap
    exact cap
  exact (show eval x w = eval (x ∘ σ) (w ∘ σ) by
    rw [← val,back]).trans_le (full _ ok _)

end Graviterra.Facets
end
