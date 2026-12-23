module
public import TetraStereo.Gaussian.ParameterBudget

/-! # Graviterra · The scalar involution on the least generated diagram -/
@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian Graviterra.Dyadic

variable {W I J : Type} [AddCommGroup W] [Module ℚ W]
  {q : Raw →+ W} {R : Rank W} {D : Labels W}

def rationalMap [Fintype I] (a : J → I → ℚ) (v : I → W) : J → W :=
  fun j => ∑ i, a j i • v i

/-- The primitive rules include all finite rational matrix constructions. -/
theorem Laws.matrices (h : Laws q R D) [Fintype I] [Fintype J] (a : J → I → ℚ)
    {P P' : Set (I → W)} {Q : Set (J → W)} (hp : D I P) (hp' : D I P') (hq : D J Q) :
    D (I ⊕ J) {v | v ∘ Sum.inl ∈ P ∧ v ∘ Sum.inr ∈ Q} ∧
    D I {v | ∃ x ∈ P, ∃ y ∈ P', x + y = v} ∧
    D J (rationalMap a '' P) ∧ D I (rationalMap a ⁻¹' Q) ∧
    D I {v | rationalMap a v = 0} := by
  let L : ScalarTerms.WithLinear h.old ℚ := ⟨h.scalar,h.add⟩
  exact ⟨h.old.cap (h.old.pull Sum.inl hp) (h.old.pull Sum.inr hq),
    ScalarMatrixRules.sum L hp hp',ScalarMatrixRules.image L a hp,ScalarMatrixRules.preimage L a hq,
    ScalarMatrixRules.preimage L a (ScalarTable.bot_has h.old)⟩

/-- The diagram is determined by the specified data in every finite arity. -/
theorem LeastDiagram.unique {A : Labels W} {F : Selectors W}
    (hD : LeastDiagram q R F D) (hA : LeastDiagram q R F A) [Fintype I] (P : Set (I → W)) :
    D I P ↔ A I P := by
  exact ⟨hD.2.2 A hA.1 hA.2.1,hA.2.2 D hD.1 hD.2.1⟩

theorem least_exchange (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (M : Field2 →+* AddMonoid.End W)
      (L : Index → W → W) (F : (Index → Option Index) → W → W) (R : Rank W) (D : Labels W),
      calibrated u q R ∧ LeastDiagram q R F D ∧ Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, U (q x) = q (applyShear x)) ∧
      (∀ a : Int2, ∀ x, M (algebraMap Int2 Field2 a) (q x) = q (applyScalar a x)) ∧
      (∀ g x, L g (q x) = q (fun n w h => x n w (g⁻¹ * h))) ∧
      (∀ e x, F e (q x) = q (fun n w h => (e h).elim 0 (x n w))) ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P) ∧
      arithmetic q (graph U) ∧ ¬ D Bool (graph U) ∧
      (∀ c, central (arithmetic q) (M c) ∧ Bijective (fun x => M c x - U x)) ∧
      (∀ Y, D Bool (graph Y) ∨ central (arithmetic q) Y → Bijective (fun x => Y x - U x)) ∧
      ∃ bad : Set Field2, bad.Countable ∧
        (∀ c, c ∉ bad ↔ ∃ j : W ≃ₗ[ℚ] W, (∀ x, j (U x) = M c (j x)) ∧
          ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v, v ∈ P ↔ j ∘ v ∈ P) ∧
        ∀ c ∉ bad, ∃ J : W ≃ₗ[ℚ] W,
        Involutive J ∧ (∀ x, J (U x) = M c (J x)) ∧ (∀ x, J (M c x) = U (J x)) ∧
        (∀ e x, J (F e x) = F e (J x)) ∧
        (∀ g x, J (L g x) = L g (J x)) ∧
        (∀ K [Fintype K] P, D K P → (fun v => J ∘ v) '' P = P) ∧
        ¬ central (arithmetic q) U ∧
        let alt := fun P : Set (Bool → W) => arithmetic q ((fun v => J ∘ v) '' P)
        central alt U ∧ ¬ central alt (M c) := by
  let _ := scalars Index u hu
  let Q := Hat.realize (model Index u hu)
  let A := action Index u hu
  obtain ⟨size,all,other,noGraph,_⟩ := Seven.main u hu
  obtain ⟨hb,exactly⟩ := Seven.exact_vectors u hu
  let bad := {c | ¬ SameOldOrbit (observed Index u hu) (Seven.U u hu) (Seven.M u hu c)}
  refine ⟨(Nat.card_eq_fintype_card.trans size), V Index u hu, inferInstance,
    scalars Index u hu, Q, shear Index u hu, A, fun g => Gaussian.left u hu g, fun e => frame u hu e,
    (fun _ P => Hat.rank (S := model Index u hu) P), (fun _ P => (observed Index u hu).has P),
    fun _ [_] L => Hat.rank_hat (S := model Index u hu) L, minimal u hu, Hat.onto (model Index u hu),
    Hat.realizes_zero (model Index u hu), fun _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_,
    fun _ [_] _ h => (experiment Index u hu).old h, Hat.has_graph (model Index u hu) (stageShear Index u hu),
    noGraph, fun c => ⟨central_ordinary Index u hu c,(all c).invertible⟩,
    fun Y h => (other Y h).invertible, bad,hb,fun _ => not_not,?_⟩
  · intro a x
    have e : A (algebraMap Int2 Field2 a) = integral (dyadic Index u hu) a :=
      ordinary_base _ _
    rw [e]
    rfl
  · intro B p K _
    rw [cut_eq]
    exact Seven.contains_reports u hu B p K
  · intro c hc
    have yes : SameOldOrbit (observed Index u hu) (Seven.U u hu) (Seven.M u hu c) := not_not.mp hc
    obtain ⟨J,sym⟩ := (exactly c).2.2.2.2.2.mpr ((exactly c).1.mp yes)
    have h := Seven.solution u hu sym
    exact ⟨J,h.twice,h.forward,h.backward,(motion_witness u hu sym).frames,h.frame,fun _ [_] _ hp =>
      (h.roles.same hp).2.1,h.roles.original.2,h.roles.alternative⟩

#print axioms least_exchange

#print axioms Laws.matrices
#print axioms LeastDiagram.unique
end Graviterra.Reconstruction.ExchangeData
end
