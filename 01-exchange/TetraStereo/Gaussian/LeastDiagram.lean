module
public import TetraStereo.Gaussian.LiftCorrespondence

/-! # Graviterra · Least rank-closed diagram on the physical cuts -/
@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian

abbrev Labels (W : Type) := (I : Type) → Set (I → W) → Prop
abbrev Selectors (W : Type) := (Index → Option Index) → W → W

variable {W : Type} [AddCommGroup W] [Module ℚ W]
  {q : Raw →+ W} {R : Rank W} {D : Labels W}

/-- Primitive linear operations, rational equations and rank closure inside arithmetic labels. -/
structure Laws (q : Raw →+ W) (R : Rank W) (D : Labels W) : Prop where
  each : ∀ {I : Type} [Fintype I] {P}, D I P → arithmetic q P
  full : ∀ {I : Type} [Fintype I], D I Set.univ
  cap : ∀ {I : Type} [Fintype I] {P Q}, D I P → D I Q → D I (P ∩ Q)
  sub : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Option J) {P}, D I P →
    D J {v | put v 0 ∘ f ∈ P}
  drop : ∀ {I : Type} [Fintype I] {P}, D (Option I) P → D I {u | ∃ v, put u v ∈ P}
  diag : D Bool {u | u false = u true}
  scalar : ∀ c : ℚ, D Bool (graph (c • ·))
  add : D (Option Bool) (addition W)
  closed : ∀ {I : Type} [Fintype I] {P}, arithmetic q P →
    (∀ ε : ℝ, 0 < ε → ∃ Q, D I Q ∧ R I P + R I Q - 2 * R I (P ∩ Q) < ε) → D I P

def Includes (D A : Labels W) :=
  ∀ {I : Type} [Fintype I] {P}, D I P → A I P

def Sensors (q : Raw →+ W) (F : Selectors W) (D : Labels W) :=
  (∀ B p I [Fintype I], D I (cut q B p I)) ∧ (∀ e, D Bool (graph (F e)))

def LeastDiagram (q : Raw →+ W) (R : Rank W) (F : Selectors W) (D : Labels W) :=
  Laws q R D ∧ Sensors q F D ∧ ∀ A, Laws q R A → Sensors q F A → Includes D A

def Laws.old (h : Laws q R D) : ScalarTerms.Old W where
  has := fun {I} P => D I P
  full := h.full
  cap := h.cap
  sub := h.sub
  drop := h.drop
  diag := h.diag

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem cut_eq (B : Frames Index) (p : Tests Index) (K : Type) :
    cut (Hat.realize (model Index u hu)) B p K = Hat.hat (frameCut (Seven.reports B p) K u hu) := by
  have ce (N m : ℕ) : coordinates N m = Shear.read N m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg liftRead ih
  simp only [cut, ce]
  ext z
  constructor
  · rintro ⟨f,h,rfl⟩
    exact ⟨f,fun n w k i => (physical_mem n (B n i) (p n i) _).mpr (h n w k i),rfl⟩
  · rintro ⟨f,h,rfl⟩
    exact ⟨f,fun n w k i => (physical_mem n (B n i) (p n i) _).mp (h n w k i),rfl⟩

theorem as_reports (B : Frames Index) (p : Tests Index) :
    ∃ B' p', Seven.reports B' p' = tested B p := by
  let undo : Test → Test := fun t => (t.1,t.2.1,t.2.2.1,t.2.2.2 / Real.sqrt 2)
  have scale (t : Test) : Gaussian.normalized (undo t) = t := by
    simp only [Gaussian.normalized,undo,mul_div_cancel₀ _ (show Real.sqrt 2 ≠ 0 by positivity)]
  have eq {N} (F : Frame N) : inOrder (inOrder F occupancy.symm) occupancy = F := by
    simp only [inOrder,Equiv.symm_symm,mul_assoc,perm_inv,mul_one]
    simp only [← mul_assoc, perm_inv, one_mul]
  refine ⟨fun n i => inOrder (B n i) occupancy.symm, fun n i => undo (p n i), ?_⟩
  funext n i
  exact congrArg₂ (fun b (t : Test) => (⟨b,t.score,t.threshold (depth n)⟩ : Adapted (depth n) (slots n)))
    (eq (B n i)) (scale (p n i))

theorem minimal [Module ℚ (V Index u hu)] :
    LeastDiagram (Hat.realize (model Index u hu)) (fun _ P => Hat.rank (S := model Index u hu) P)
      (fun e => frame u hu e) (fun _ P => (observed Index u hu).has P) := by
  let d := data u hu (codes Index)
  let O := observed Index u hu
  have l := ScalarGenerated.lin d
  refine ⟨⟨(experiment Index u hu).old,O.full,O.cap,O.sub,O.drop,O.diag,l.scalar,l.sum,
    fun p h => ScalarGenerated.closed d p h⟩,⟨?_,fun e => has_frame u hu (codes Index) e⟩,?_⟩
  · intro B p I _
    rw [cut_eq]
    exact Seven.contains_reports u hu B p I
  intro A h hS I _ P hp
  refine ScalarGenerated.least (D := h.old) d (fun p t => h.closed p t)
    ⟨h.scalar,h.add⟩ ?_ hp
  rintro (c|e)
  · obtain ⟨B,p,he⟩ := as_reports (prototype c.1) (fun _ => Shear.rational ∘ c.2)
    have hit := hS.1 B p Unit
    rw [cut_eq,he] at hit
    exact hit
  exact hS.2 e

#print axioms minimal
end Graviterra.Reconstruction.ExchangeData
end
