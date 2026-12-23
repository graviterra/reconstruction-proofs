module
public import TetraStereo.Vertices
public import TetraStereo.Roots
public import TetraStereo.Sign
public import TetraStereo.Moment

@[expose] public section
/-!
# Graviterra · Attaining the two measurement bounds
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ties
open Finset Graviterra.Cyclic Graviterra.Capacity
open scoped Classical

theorem signed_selection {I : Type} [Fintype I] (d p : ℕ) (hd : 2 ≤ d) (hp : d < p)
    (k : Fintype.card I + 1 ≤ F d p) :
    ∃ (R : I → Finset ℕ) (s : I → ℝ), Function.Injective R ∧
      (∀ i, (R i).card = d) ∧ (∀ i, R i ⊆ range p) ∧
      (∀ i, R i ≠ range d) ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, ∀ t ∈ range p, 0 ≤ s i * ∏ n ∈ R i, ((t:ℝ) - n) := by
  obtain ⟨R,inj,size,sub,omitFirst,par⟩ := patterns d p hd hp k
  choose s unit nonneg using fun i => Graviterra.Sign.signs (par i)
  exact ⟨R,s,inj,size,sub,omitFirst,unit,nonneg⟩


variable {I D : Type} [Fintype I] [Fintype D] [Nontrivial D] [Nonempty I]

theorem vertex_realization :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ threshold (Fintype.card D) (Fintype.card I) := by
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  by_cases one : Fintype.card I ≤ 1
  · have pos := Fintype.card_pos (α := I)
    obtain ⟨A,G,Q,inj,v,b⟩ := base_examples (show Fintype.card I ≤ Fintype.card D by omega)
    refine ⟨A,G,Q,inj,v,?_⟩
    rw [show Fintype.card I = 1 by omega, threshold_one]
    simpa [basePrice,one] using b
  have rest := (threshold_iff hd (show 2 ≤ Fintype.card I by omega)).mp
    (le_refl (threshold (Fintype.card D) (Fintype.card I)))
  obtain ⟨R,s,i,c,sub,g,u,nn⟩ := signed_selection _ _ hd rest.1 rest.2
  exact moment_realization _ _ hd (Nat.le_of_succ_le rest.1) rfl R s i c sub g u nn

theorem panels_exist :
    ∃ A : I → D → ℝ, ∃ H, (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧
      (∃ E, Forces A H E ∧ E.card ≤ Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
      (∃ E, Determines A H E ∧ E.card ≤ min (Fintype.card I * Fintype.card D)
        (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  obtain ⟨A,G,Q,inj,v,b⟩ := vertex_realization (I:=I) (D:=D)
  obtain ⟨H,law,ha,pos⟩ := tighten A G Q inj v
  refine ⟨A,H,law,ha,(forcing_vertices law ha _).mpr
    ⟨Q,pos,Nat.add_le_add_left b _⟩,(recovery_vertices law ha _).mpr ?_⟩
  rcases le_total (Fintype.card I * Fintype.card D)
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) with l|l
  · exact ⟨∅,∅,by simp [positions],by simp [min_eq_left l]⟩
  exact ⟨univ,Q,pos,by simp [min_eq_right l,b]⟩

theorem cyclic_minima
    (bound : ∀ (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)),
      2 ≤ V.card → (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ →
      V.card+1 ≤ F (Fintype.card D) Q.card) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  exact cyclic_reduction bound (fun _ => vertex_realization)

#print axioms panels_exist
#print axioms vertex_realization
#print axioms cyclic_minima
end Graviterra.Ties
end

