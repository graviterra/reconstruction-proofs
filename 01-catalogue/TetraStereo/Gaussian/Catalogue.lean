module
public import TetraStereo.Gaussian.Part29

@[expose] public section

noncomputable section
namespace Graviterra.Reconstruction.CatalogueData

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

/-- A catalogue is a subfamily of observed relations, countable and dense in every arity. -/
def Catalogue {W : Type} (R : Rank W) (D A : Obs W) :=
  (∀ (I : Type) [Fintype I], {P | A I P}.Countable) ∧
  (∀ {I : Type} [Fintype I] {P}, A I P → D I P) ∧
  ∀ {I : Type} [Fintype I] {P}, D I P → ∀ ε : ℝ, 0 < ε →
    ∃ Q, A I Q ∧ R I P + R I Q - 2 * R I (P ∩ Q) < ε

/-- The rank of the selected readout on successful inputs. -/
def readout {W I J K : Type} [AddCommGroup W] (R : Rank W) (P : Set (I → W))
    (i o : J → I) (k : K → I) (X : W →+ W) : ℝ :=
  R K ((fun v : I → W => v ∘ k) '' {v ∈ P | v ∘ o - X ∘ (v ∘ i) = 0})

def agreement {W : Type} [AddCommGroup W] (R : Rank W) (D : Obs W) (U X : W →+ W) :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P}, D I P →
    ∀ (i o : J → I) (k : K → I), readout R P i o k U = readout R P i o k X

def avoids {W : Type} [AddCommGroup W] (D : Obs W) (X : W →+ W) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P Z}, D I P → D J Z → ∀ i o : J → I,
    (∀ v ∈ P, v ∘ i ∈ Z → v ∘ o ∈ Z) → ∀ v ∈ P, v ∘ o = X ∘ (v ∘ i) → v ∘ i ∈ Z

/-- The finite-sum test compares an arbitrary arithmetic candidate with the positive
integer multipliers. The candidate need not be invertible or preserve the observations. -/
def integerTest {W : Type} [AddCommGroup W] (R : Rank W) (A : Obs W) (X : W →+ W) :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P}, A I P →
    ∀ (i o : J → I) (k : K → I) (F : Finset ℕ), (∀ a ∈ F, 0 < a) →
      (∑ a ∈ F, |readout R P i o k (a : AddMonoid.End W) - readout R P i o k X|) ≤
        R J ((fun v : I → W => v ∘ i) '' P)

set_option maxHeartbeats 900000

open ScalarTable ScalarTerms ScalarMeets

private theorem positive_unique (f : ℕ → ℝ) (a b β : ℝ)
    (left : ∀ F : Finset ℕ, (∀ n ∈ F, 0 < n) → (∑ n ∈ F, |f n - a|) ≤ β)
    (right : ∀ F : Finset ℕ, (∀ n ∈ F, 0 < n) → (∑ n ∈ F, |f n - b|) ≤ β) : a = b := by
  have step (x : ℝ)
      (h : ∀ F : Finset ℕ, (∀ n ∈ F, 0 < n) → (∑ n ∈ F, |f n - x|) ≤ β)
      (s : Finset ℕ) : (∑ n ∈ s, |f (n+1) - x|) ≤ β := by
    have e := h (s.image Nat.succ) (by
      intro n hn
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
      exact Nat.succ_pos _)
    rw [Finset.sum_image Nat.succ_injective.injOn] at e
    exact e
  exact unique_reference (fun n => f (n+1)) id injective_id (step a left) (step b right)

private theorem whole {V : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
    {H : Ambient S} {D : Old V} {X Y : V →+ V} (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    {A : Obs V} (cat : Catalogue (fun _ P => S.G.d P) (fun _ [_] P => D.has P) A)
    (same : agreement (fun _ P => S.G.d P) A X Y) : Agrees S D X Y := by
  apply (ScalarSingle.agrees_iff_unary T hd hx hy).mpr
  intro I J _ _ P hp i o k
  let e := Fintype.equivFin J
  let Q := ScalarSingle.encode P i o k e
  have hQ : D.has Q := ScalarSingle.encode_old hp i o k e
  have val : value S Q X X = value S Q Y Y := by
    apply sub_eq_zero.mp
    by_contra h
    have pos := abs_pos.mpr h
    obtain ⟨B,hB,d⟩ := cat.2.2 hQ _ (half_pos pos)
    have old : D.has B := cat.2.1 hB
    have eq : value S B X X = value S B Y Y := by
      unfold value
      rw [← T.one (H.alg.observe (hd old) hx hx),← T.one (H.alg.observe (hd old) hy hy),
        ← ScalarSingle.response_eq,← ScalarSingle.response_eq]
      exact same hB ScalarSingle.input ScalarSingle.output Sum.inl
    have x := (lipschitz T hx hx (hd hQ) (hd old)).trans_lt d
    have y := (lipschitz T hy hy (hd hQ) (hd old)).trans_lt d
    rw [abs_sub_comm, ← eq] at y
    linarith only [x,y,abs_sub_le (value S Q X X) (value S B X X) (value S Q Y Y)]
  unfold value at val
  rw [← T.one (H.alg.observe (hd hQ) hx hx),← T.one (H.alg.observe (hd hQ) hy hy),
    ScalarSingle.encoded, ScalarSingle.encoded] at val
  exact val

private theorem compareCatalogue {V : Type} [AddCommGroup V] {R : Rank V}
    {A : Obs V} {U X : V →+ V} (hU : integerTest R A U) (hX : integerTest R A X) :
    agreement R A U X := by
  intro I J K _ _ _ P hp i o k
  exact positive_unique (fun n => readout R P i o k (n : AddMonoid.End V))
    (readout R P i o k U) (readout R P i o k X) (R J ((fun v : I → V => v ∘ i) '' P))
    (hU hp i o k) (hX hp i o k)

/-- Graviterra · The four orbit criteria, including the catalogue test with strictly
positive integers. The same countable dense family works for all arithmetic candidates,
and the equivalence holds for every countable dense subfamily of these observations. -/
theorem gaussian_catalogue (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (D : Obs W) (R : Rank W)
      (L : (Index → Option Index) → W → W),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, U (q x) = q (applyShear x)) ∧ calibrated u q R ∧
      (∀ e x, L e (q x) = q (fun n w h => (e h).elim 0 (x n w))) ∧
      (∀ e, D Bool (graph (L e))) ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P) ∧
      arithmetic q (graph U) ∧ ¬ D Bool (graph U) ∧
      (∃ A, Catalogue R D A ∧
        ∀ K [Fintype K] P, D K P ↔ arithmetic q P ∧
          ∀ ε : ℝ, 0 < ε → ∃ Q, A K Q ∧ R K P + R K Q - 2 * R K (P ∩ Q) < ε) ∧
      ∀ X : W →+ W, arithmetic q (graph X) →
        (orbit D U X ↔ stable D X ∧ avoids D X) ∧
        (orbit D U X ↔ agreement R D U X) ∧
        ∀ A, Catalogue R D A → (orbit D U X ↔ integerTest R A X) := by
  classical
  let _ := scalars Index u hu
  let Q := Hat.realize (model Index u hu)
  let D := observed Index u hu
  let R : Rank (V Index u hu) := fun _ P => Hat.rank (S := model Index u hu) P
  let U := shear Index u hu
  have hU := Hat.has_graph (model Index u hu) (stageShear Index u hu)
  obtain ⟨_,_,_,noGraph,_⟩ := Seven.main u hu
  obtain ⟨_,_,tests⟩ := Seven.arithmetic_orbit u hu
  refine ⟨Nat.card_eq_fintype_card.trans Gaussian.Binary.order, V Index u hu, inferInstance,
    scalars Index u hu, Q, U, (fun _ [_] P => D.has P), R, fun e => frame u hu e,
    Hat.onto (model Index u hu), Hat.realizes_zero (model Index u hu), fun _ => rfl,
    fun _ [_] L => Hat.rank_hat (S := model Index u hu) L, fun _ _ => rfl,
    fun e => has_frame u hu (codes Index) e, ?_,
    fun _ [_] _ h => (experiment Index u hu).old h, hU, noGraph, ?_, ?_⟩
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
  · refine ⟨fun _ [_] P => (testsBase Index u hu).has P, ⟨?_,?_,?_⟩,?_⟩
    · exact ScalarSyntax.finite_countable (ScalarGenerated.expanded (sensors u hu (codes Index)))
    · exact fun {_} [_] {_} h => tests_in Index u hu h
    · exact fun {_} [_] {_} h => h.2
    · exact fun _ [_] _ => Iff.rfl
  · intro X hx
    have a := (tests X hx).1
    refine ⟨a.quotient,a.scores,?_⟩
    intro A cat
    have budget : integerTest R A U := by
      intro I J K _ _ _ P h i o k s _
      have v := (rank_errors u hu (cat.2.1 h) i o k (s.image Cubic.q)).1
      rw [Finset.sum_image (experiment Index u hu).inj.injOn] at v
      simp only [comparison] at v
      exact v
    constructor
    · intro hon I J K _ _ _ P h i o k s hs
      have same : readout R P i o k U = readout R P i o k X :=
        a.scores.mp hon (cat.2.1 h) i o k
      rw [← same]
      exact budget h i o k s hs
    · intro h
      apply a.scores.mpr
      apply whole (Hat.ranks _) (experiment Index u hu).old hU hx cat
      exact compareCatalogue budget h

#print axioms gaussian_catalogue

end Graviterra.Reconstruction.CatalogueData
end
