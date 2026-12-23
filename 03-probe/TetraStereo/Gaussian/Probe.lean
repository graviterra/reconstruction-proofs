module
public import TetraStereo.Gaussian.Part26
public import TetraStereo.Gaussian.Part28
public import TetraStereo.Gaussian.Part36
@[expose] public section

noncomputable section
namespace Graviterra.Reconstruction.GaussianData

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

/-- A one-coordinate arithmetic predicate together with its normalized logarithmic rank. -/
def hasRank {W : Type} [AddCommGroup W] (u : Ultrafilter ℕ) (q : Raw →+ W) (P : Set W) (r : ℝ) : Prop :=
  ∃ L : (n : ℕ) → AddSubgroup (Unit → E n),
    {z | ∃ f : (n : ℕ) → Inputs n → Unit → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = (fun _ => z)} = P ∧
    limUnder (u : Filter ℕ) (fun n => Real.log (Nat.card (L n)) / Real.log (Nat.card (E n))) = r

/-- A half-rank rational probe identifies the full projective function class.
Distinct images split the whole space, though every score cut is fixed.
The last two clauses give the sharp radius and a simultaneous center at each rank. -/
theorem gaussian_probe (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (ρ : RatFunc Field2 →+* AddMonoid.End W)
      (X : Set W) (D : (K : Type) → [Fintype K] → Set (K → W) → Prop),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, ρ RatFunc.X (q x) = q (applyShear x)) ∧
      (∀ a : Int2, ∀ x, ρ (RatFunc.C (algebraMap Int2 Field2 a)) (q x) = q (applyScalar a x)) ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P ∧
        ∀ a, a ≠ 0 → (fun v => ρ a ∘ v) '' P = P) ∧
      (∃ L : Submodule ℚ W, (L : Set W) = X) ∧ hasRank u q X (1/2) ∧
      (∀ a, arithmetic q (graph (ρ a))) ∧
      (∀ a, a ≠ 0 → hasRank u q (ρ a '' X) (1/2)) ∧
      (∀ a b, a ≠ 0 → b ≠ 0 →
        let A := ρ a '' X
        let B := ρ b '' X
        (A = B ↔ ∃ c : Field2, a / b = RatFunc.C c) ∧
        (A ≠ B → A ∩ B = {0} ∧ ∀ z, ∃ x ∈ A, ∃ y ∈ B, x + y = z)) ∧
      (∀ Y r, hasRank u q Y r → ∃ a, a ≠ 0 ∧ ∃ t, hasRank u q ((ρ a '' X) ∩ Y) t ∧
        1/2 ≤ 1/2 + r - 2*t) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ Y, hasRank u q Y r ∧
        (∀ A : AddMonoid.End W, arithmetic q (graph A) → Bijective A → A '' Y = Y) ∧
        ∀ a, a ≠ 0 → hasRank u q ((ρ a '' X) ∩ Y) (r/2) := by
  let _ := scalars Index u hu
  let Q := Hat.realize (model Index u hu)
  obtain ⟨size,L,single,half,h,_⟩ := Probe.seven_probe u hu
  have rank_iff (Y : Set (V Index u hu)) (r : ℝ) : hasRank u Q Y r ↔
      Hat.Single Y ∧ Hat.weight Y = r := by
    constructor
    · rintro ⟨P,e,p⟩
      have he : Hat.un (S := model Index u hu) P = Y := e
      exact ⟨⟨P,he⟩,by rw [← he]; exact (Hat.weight_un (S := model Index u hu) P).trans p⟩
    · rintro ⟨⟨P,rfl⟩,e⟩
      exact ⟨P,rfl,(Hat.weight_un P).symm.trans e⟩
  refine ⟨(Nat.card_eq_fintype_card.trans size), V Index u hu, inferInstance,
    scalars Index u hu, Q, shearFunctions Index u hu, Probe.sensor Index u hu,
    (fun _ [_] P => (observed Index u hu).has P), Hat.onto (model Index u hu),
    Hat.realizes_zero (model Index u hu), ?_, ?_, ?_,
    fun _ [_] _ hp => ⟨(experiment Index u hu).old hp,h.invisible hp⟩,L,
    (rank_iff _ _).mpr ⟨single,half⟩, h.code.labels,
    fun _ ha => (rank_iff _ _).mpr (h.code.image ha),?_,?_,?_⟩
  · intro x
    rw [shearFunctions_X]
    rfl
  · intro a x
    rw [shearFunctions_C]
    have e : action Index u hu (algebraMap Int2 Field2 a) = integral (dyadic Index u hu) a :=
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
  · intro a b ha hb
    exact ⟨h.code.recover ha hb, fun ne => h.code.apart ha hb (fun e => ne (h.code.equal ha hb e))⟩
  · intro Y r hr
    obtain ⟨named,e⟩ := (rank_iff _ _).mp hr
    obtain ⟨a,ha,low⟩ := h.code.lower_bound named
    refine ⟨a,ha,_,(rank_iff _ _).mpr ⟨Probe.single_cap (h.code.image ha).1 named,rfl⟩,?_⟩
    unfold Probe.dist at low
    rwa [(h.code.image ha).2,e] at low
  · intro r h0 h1
    obtain ⟨named,e,fixed,all⟩ := Probe.gaussian_spectrum Index u hu h0 h1
    exact ⟨_,(rank_iff _ _).mpr ⟨named,e⟩,fixed,
      fun a ha => (rank_iff _ _).mpr ⟨Probe.single_cap (h.code.image ha).1 named,(all h.code a ha).1⟩⟩

#print axioms gaussian_probe

end Graviterra.Reconstruction.GaussianData
end
