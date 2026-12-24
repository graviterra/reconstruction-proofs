module
public import TetraStereo.Gaussian.Part24
public import TetraStereo.Gaussian.Part30
public import TetraStereo.Gaussian.Part31
public import TetraStereo.Gaussian.Part35
@[expose] public section

noncomputable section
namespace Graviterra.Reconstruction.OperationalData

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

open MeasureTheory

/-- An arity-indexed collection of observations. -/
abbrev Obs (W : Type) := (K : Type) → [Fintype K] → Set (K → W) → Prop
abbrev Rank (W : Type) := (K : Type) → Set (K → W) → ℝ

/-- Every displayed rank on a label is fixed by the finite groups, including labels
with several representatives. -/
def calibrated {W : Type} [AddCommGroup W] (u : Ultrafilter ℕ) (q : Raw →+ W) (R : Rank W) :=
  ∀ (K : Type) [Fintype K] (L : (n : ℕ) → AddSubgroup (K → E n)),
    R K {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = z} =
    limUnder (u : Filter ℕ) (fun n => Real.log (Nat.card (L n)) / Real.log (Nat.card (E n)))

def stable {W : Type} (D : Obs W) (X : W → W) : Prop :=
  ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v ∈ P, X ∘ v ∈ P

def orbit {W : Type} [AddCommGroup W] [Module ℚ W] (D : Obs W) (X Y : W →+ W) : Prop :=
  ∃ J : W ≃ₗ[ℚ] W, (∀ x, J (X x) = Y (J x)) ∧
    ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v, v ∈ P ↔ J ∘ v ∈ P

/-- Nonnegative constants that control every observed quotient test.
The first summand is the input and the second is the output. -/
def admissibleRates {W : Type} [AddCommGroup W] (R : Rank W) (D : Obs W) (X : W →+ W) :
    Set ℝ :=
  {a : ℝ | 0 ≤ a ∧
    ∀ (J : Type) [Fintype J] (B : Set (J ⊕ J → W)) (Z : Set (J → W)),
      D (J ⊕ J) B → D J Z →
      (∀ v ∈ B, v ∘ Sum.inl = 0 → v ∘ Sum.inr ∈ Z) →
      {v | v ∘ Sum.inl ∈ Z ∧ v ∘ Sum.inr ∈ Z} ⊆ B →
      let start := fun v : J ⊕ J → W => v ∘ Sum.inl
      let hits := {v ∈ B | (fun j => v (Sum.inr j) - X (v (Sum.inl j))) = 0}
      R J (start '' hits) - R J Z ≤ a * (R J (start '' B) - R J Z)}

/-- For arithmetic marks preserving the observations, the theorem below shows
that this infimum belongs to the set of admissible constants. -/
def operational {W : Type} [AddCommGroup W] (R : Rank W) (D : Obs W) (X : W →+ W) :=
  sInf (admissibleRates R D X)

/-- The observable integer data and the class of marks under comparison. -/
def matchesGrid {W : Type} [AddCommGroup W] (q : Raw →+ W) (D : Obs W)
    (F : AddMonoid.End W → ℝ → ℝ) (X : AddMonoid.End W) : Prop :=
  Bijective X ∧ arithmetic q (graph X) ∧ stable D X ∧
    ∀ n : ℕ, F X ((n:ℝ)+1) = max (((n:ℝ)+1)*(5/6)-2) 0

/-- A trajectory contributes only if all consecutive steps follow X.
The two terms in the cost are the ranks of the prefix and of the whole predicate. -/
def gain {W : Type} [AddCommGroup W] (R : Rank W) (X : W →+ W) (n : ℕ) (t : ℝ) (J : Type)
    (P : Set (Fin (n+2) × J → W)) : ℝ :=
  let first := fun e : Fin (n+1) × J => (e.1.castSucc,e.2)
  let last := fun e : Fin (n+1) × J => (e.1.succ,e.2)
  let trajectories := {z ∈ P | (fun e => z (last e) - X (z (first e))) = 0}
  ((n:ℝ)+1+t) * R _ trajectories -
    ((1-t) * R _ ((fun z => z ∘ first) '' P) + t * R _ P)

/-- A subprobability degree law, its exact prediction formula at every width,
the graph and orbit tests, and the onset defining the prediction rate. -/
def profile {W : Type} [AddCommGroup W] [Module ℚ W] (R : Rank W) (D : Obs W)
    (U X : W →+ W) (F : ℝ → ℝ) (r : ℝ) (μ : Measure ℝ) : Prop :=
  μ (Set.Iio 1) = 0 ∧ μ Set.univ ≤ 1 ∧ (∀ x, F x = ∫ d, max (x-d) 0 ∂μ) ∧
  (∀ n : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ (J : Type) [Fintype J],
    IsGreatest {v | ∃ P, D (Fin (n+2) × J) P ∧ gain R X n t J P = v}
      ((Fintype.card J : ℝ) * F ((n:ℝ)+1+t))) ∧
  (∀ x, μ (Set.Iio x) = 0 ↔ x * r ≤ 1) ∧
  (D Bool (graph X) ↔ μ = Measure.dirac 1) ∧
  IsLeast {a : ℝ | ∃ P, D Bool P ∧
    R Bool P + R Bool (graph X) - 2 * R Bool (P ∩ graph X) = a} (1 - F 2) ∧
  (orbit D U X ↔ μ = 0) ∧ (r = 0 ↔ μ = 0)

abbrev Param := Set.Icc (5/12:ℝ) (1/2)

/-- The marked degree law and the full continuum of distinct prediction rates
with identical integer readings in one orbit of the original Gaussian geometry. -/
theorem gaussian_extended (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (D : Obs W) (R : Rank W)
      (F : AddMonoid.End W → ℝ → ℝ) (r : AddMonoid.End W → ℝ)
      (T : Param → AddMonoid.End W),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, U (q x) = q (applyShear x)) ∧ calibrated u q R ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P) ∧
      (∀ X : W →+ W, arithmetic q (graph X) → stable D X →
        ∃! μ, profile R D U X (F X) (r X) μ) ∧
      (∀ X : W →+ W, arithmetic q (graph X) → stable D X →
        1 ∈ admissibleRates R D X ∧ IsLeast (admissibleRates R D X) (r X) ∧
        0 ≤ r X ∧ r X ≤ 1 ∧ r X = operational R D X) ∧
      (∀ a : ℝ, (∃ X, matchesGrid q D F X ∧ r X = a) ↔ a ∈ Param) ∧
      (∀ x y : ℝ, (∃ X, matchesGrid q D F X ∧ F X x = y) ↔
        y ∈ Set.Icc (max (x*(5/6)-2) 0) (max (x*(1/2)-1) 0 + max (x*(1/3)-1) 0)) ∧
      (∀ b : Param, ∀ a : ℝ, (∃ X, matchesGrid q D F X ∧ orbit D (T b) X ∧ r X = a) ↔
        a ∈ Param) ∧
      (∀ b : Param, ∀ x y : ℝ, (∃ X, matchesGrid q D F X ∧ orbit D (T b) X ∧ F X x = y) ↔
        y ∈ Set.Icc (max (x*(5/6)-2) 0) (max (x*(1/2)-1) 0 + max (x*(1/3)-1) 0)) ∧
      Injective T ∧ (∀ a b, orbit D (T a) (T b)) ∧
      ∀ a : Param, Bijective (T a) ∧ arithmetic q (graph (T a)) ∧ stable D (T a) ∧
        r (T a) = a.val ∧ (∀ x, F (T a) x = max (x*a.val-1) 0 + max (x*(5/6-a.val)-1) 0) ∧
        (∀ n : ℕ, F (T a) ((n:ℝ)+1) = max (((n:ℝ)+1)*(5/6)-2) 0) ∧
        F (T a) (12/5) = 12/5*a.val-1 := by
  let _ := scalars Index u hu
  let Q := Hat.realize (model Index u hu)
  let D := observed Index u hu
  obtain ⟨segment,all⟩ := Seven.one_orbit u hu
  have same (X : AddMonoid.End (V Index u hu)) :
      matchesGrid Q (fun _ [_] P => D.has P) (ScalarIteration.History.curve D) X ↔
        ProbabilityMask.Eligible D X := by
    constructor
    · rintro ⟨hbij,hx,hp,hgrid⟩
      obtain ⟨μ,h,_⟩ := Seven.marked u hu X hx hp
      refine ⟨hbij,hx,hp,?_⟩
      funext n
      exact (h.integer n).trans ((h.represents.formula _).symm.trans (hgrid n))
    · rintro ⟨hbij,hx,hp,hgrid⟩
      obtain ⟨μ,h,_⟩ := Seven.marked u hu X hx hp
      exact ⟨hbij,hx,hp,fun n =>
        (h.represents.formula _).trans ((h.integer n).symm.trans (congrFun hgrid n))⟩
  refine ⟨Nat.card_eq_fintype_card.trans Gaussian.Binary.order, V Index u hu, inferInstance,
    scalars Index u hu, Q, shear Index u hu, (fun _ [_] P => D.has P),
    (fun _ P => Hat.rank (S := model Index u hu) P),
    ScalarIteration.History.curve D, ScalarIteration.rate D,
    ContinuousFamily.member Index u hu, Hat.onto (model Index u hu),
    Hat.realizes_zero (model Index u hu), fun _ => rfl,
    fun _ [_] L => Hat.rank_hat (S := model Index u hu) L, ?_,
    fun _ [_] _ h => (experiment Index u hu).old h, ?_,
    ?_,?_,?_,?_,?_,segment.injective, segment.orbit, ?_⟩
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
  · intro X hx keep
    obtain ⟨μ,h,_⟩ := Seven.marked u hu X hx keep
    refine ⟨μ,⟨h.represents.support,h.represents.total,h.represents.formula,?_,
      h.onset,h.named,?_,h.vectors,h.no_prediction⟩,?_⟩
    · intro n t ht J _
      rw [h.represents.formula]
      exact h.optimal n t ht J
    · rw [h.represents.formula]
      exact h.nearest
    · rintro ν ⟨support,total,formula,_⟩
      exact (h.represents.unique ⟨support,total,formula⟩).symm
  · intro X hx _keep
    have eq : {a : ℝ | ScalarIteration.Controls D X a} =
        admissibleRates (fun _ P => Hat.rank (S := model Index u hu) P)
          (fun _ [_] P => D.has P) X := by
      ext a
      constructor
      · rintro ⟨ha,le⟩
        exact ⟨ha,fun _ [_] _ _ hr hz hv hs => le ⟨hr,hz,hv,hs⟩⟩
      · rintro ⟨ha,le⟩
        exact ⟨ha,fun {_} [_] {_ _} h =>
          le _ _ _ h.relation h.zero h.vertical h.saturated⟩
    refine ⟨?_, ?_, ScalarIteration.rate_nonneg (D := D) (X := X) (experiment Index u hu).old hx,
      ScalarIteration.rate_bound (D := D) (X := X) (experiment Index u hu).old hx, congrArg sInf eq⟩
    · rw [← eq]
      exact ScalarIteration.control_one (D := D) (X := X) (experiment Index u hu).old hx
    · rw [← eq]
      exact ⟨ScalarIteration.optimal (D := D) (X := X) (experiment Index u hu).old hx, fun _ ha => ScalarIteration.rate_le ha⟩
  · intro a
    simpa only [same] using! all.rates a
  · intro x y
    simpa only [same] using! all.readings x y
  · intro b a
    simpa only [same] using! segment.rate_range all b a
  · intro b x y
    simpa only [same] using! segment.observation_range all b x y
  · intro a
    have h := segment.law a
    exact ⟨h.fits.1,h.fits.2.1,h.fits.2.2.1,h.exact_rate,
      congrFun h.curve_eq, fun n => (congrFun h.curve_eq _).trans
        (RealDegree.Bracket.integer a.property n),segment.calibrates a⟩

#print axioms gaussian_extended

end Graviterra.Reconstruction.OperationalData
end
