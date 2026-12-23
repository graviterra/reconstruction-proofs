module
public import TetraStereo.Gaussian.Part30
@[expose] public section

noncomputable section
namespace Graviterra.Reconstruction.ExchangeData

open Function Filter Shear Gaussian
open scoped Topology

/-- The 168 invertible frame changes of the binary three-space. -/
abbrev Index := Gaussian.Binary.Sym

/-- One independent component per frame, at depth n + 1. -/
abbrev E (n : ℕ) := Alphabet Index n

/-- Input tuples at the given depth. -/
abbrev Inputs (n : ℕ) := Fin (n + 1) → E n

/-- One function of all the inputs at every depth. -/
abbrev Raw := (n : ℕ) → Inputs n → E n

/-- The normalized logarithmic image size tends to zero along the chosen ultrafilter. -/
def negligible (u : Ultrafilter ℕ) (x : Raw) : Prop :=
  Tendsto (fun n => Real.log (Nat.card (Set.range (x n))) / Real.log (Nat.card (E n)))
    (u : Filter ℕ) (𝓝 0)

/-- Simultaneous shear in all slots of every frame. -/
def applyShear (x : Raw) : Raw :=
  fun n w i => Shear.U (depth n) (slots n) (x n w i)

/-- Ordinary multiplication at every depth by compatible binary residues. -/
def applyScalar (a : Graviterra.Dyadic.Int2) (x : Raw) : Raw :=
  fun n w => (a.val (depth n)).val • x n w

/-- Every local finite subgroup specifies an arithmetic predicate on the quotient. -/
def arithmetic {W : Type} [AddCommGroup W] (q : Raw →+ W) {K : Type}
    (P : Set (K → W)) : Prop :=
  ∃ L : (n : ℕ) → AddSubgroup (K → E n),
    {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = z} = P

def coordinates (N : ℕ) : (m : ℕ) → Stage N m →+ Coords N m :=
  Nat.rec (motive := fun m => Stage N m →+ Coords N m)
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ g => liftRead g)

/-- On each word of exterior coordinates the signed occupancy score must reach
the chosen threshold for a nonzero coefficient. -/
def cut {W : Type} [AddCommGroup W] (q : Raw →+ W)
    (B : (n : ℕ) → Index → Frame (depth n)) (p : ℕ → Index → Test) (K : Type) :
    Set (K → W) :=
  {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
    (∀ n w k i, ∀ a : Word (slots n),
      (∑ j, triple (p n i).1 (p n i).2.1 (p n i).2.2.1 (occupancy (a j))) /
        Real.sqrt (slots n) < (p n i).2.2.2 →
          Shear.run (slots n) (B n i).dual (coordinates (depth n) (slots n) (f n w k i)) a = 0) ∧
      (fun k => q (fun n w => f n w k)) = z}

/-- A graph in two ordered coordinates. -/
def graph {W : Type} (X : W → W) : Set (Bool → W) := {x | X (x false) = x true}

/-- Centrality in a given collection of arithmetic graphs. -/
def central {W : Type} (A : Set (Bool → W) → Prop) (X : W → W) : Prop :=
  A (graph X) ∧ ∀ Y : W → W, A (graph Y) → ∀ x, X (Y x) = Y (X x)

open Graviterra.Dyadic

/-- On the original Gaussian quotient the tensor shear is maximally separated from
all ordinary multipliers, all central operators and all operators with observed
graphs. A single rational involution exchanges the shear and any given multiplier
outside one countable set, preserving all labelled observations in every finite power.
It also reverses the two centrality roles and commutes with every partial frame selector. -/
theorem gaussian_exchange (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (M : Field2 →+* AddMonoid.End W)
      (L : Index → W → W) (F : (Index → Option Index) → W → W) (D : (K : Type) → [Fintype K] → Set (K → W) → Prop),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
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
    (fun _ [_] P => (observed Index u hu).has P), Hat.onto (model Index u hu),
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
    have eq : cut Q B p K = Hat.hat (frameCut (Seven.reports B p) K u hu) := by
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
    rw [eq]
    exact Seven.contains_reports u hu B p K
  · intro c hc
    have yes : SameOldOrbit (observed Index u hu) (Seven.U u hu) (Seven.M u hu c) := not_not.mp hc
    obtain ⟨J,sym⟩ := (exactly c).2.2.2.2.2.mpr ((exactly c).1.mp yes)
    have h := Seven.solution u hu sym
    exact ⟨J,h.twice,h.forward,h.backward,(motion_witness u hu sym).frames,h.frame,fun _ [_] _ hp =>
      (h.roles.same hp).2.1,h.roles.original.2,h.roles.alternative⟩

#print axioms gaussian_exchange

end Graviterra.Reconstruction.ExchangeData
end
