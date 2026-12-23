module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part09
public import TetraStereo.Gaussian.Part14
public import TetraStereo.Gaussian.Part17
public import TetraStereo.Gaussian.Part18
public import TetraStereo.Gaussian.Part19
public import TetraStereo.Gaussian.Part21
public import TetraStereo.Gaussian.Part23

@[expose] public section

section ScalarGaussianErrors

/-!
# Graviterra — joint quantitative conclusions on Gaussian histories

The theorem is uniform over all weighted probes and their completed
diagram. Every arity and every finite set of ordinary dyadic parameters
is allowed. Testing the fixed space on any such input attains equality.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {L J K : Type} [Fintype L] [Fintype J] [Fintype K]
  {P : Set (L → V I u hu)} (hp : (observed I u hu).has P) (i o : J → L) (k : K → L)

def reading (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
    (P : Set (L → V I u hu)) (i o : J → L) (k : K → L) :=
  score (ranked (model I u hu)) P i o k

def cost (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
    (P : Set (L → V I u hu)) (i : J → L) :=
  (ranked (model I u hu)).G.d (select i '' P)

include hp

theorem rank_errors (s : Finset Dyadic.Field2) :
    (∑ c ∈ s, |reading u hu P i o k (action I u hu c) -
        reading u hu P i o k (shear I u hu)|) ≤ cost u hu P i ∧
      cost u hu P i ≤ (Fintype.card J : ℝ) := by
  refine ⟨?_,bound (Hat.ranks _) (image_has (select_has (ambient _).alg i)
    ((experiment I u hu).old hp))⟩
  simpa only [reading,cost,Cubic.orbit,pow_zero,pow_one] using
    (experiment I u hu).errors i o k hp s

theorem mean_error (s : Finset Dyadic.Field2) (hs : s.Nonempty) :
    |(∑ c ∈ s, reading u hu P i o k (action I u hu c)) / s.card -
      reading u hu P i o k (shear I u hu)| ≤ cost u hu P i / s.card :=
  ScalarPencil.mean_error _ s hs _ _ (rank_errors u hu hp i o k s).1

theorem attained (s : Finset Dyadic.Field2) (hs : 1 ∈ s) :
    (∑ c ∈ s, |reading u hu P id id id (action I u hu c) -
      reading u hu P id id id (shear I u hu)|) = cost u hu P id ∧
    |(∑ c ∈ s, reading u hu P id id id (action I u hu c)) / s.card -
      reading u hu P id id id (shear I u hu)| = cost u hu P id / s.card := by
  have e (x) : action I u hu 1 x = x := by rw [map_one]; rfl
  simpa only [reading,cost,Cubic.orbit,pow_zero,pow_one] using
    (experiment I u hu).attains hp e s hs

#print axioms rank_errors
#print axioms mean_error
#print axioms attained

end Graviterra.Gaussian
end

end ScalarGaussianErrors

section ScalarUniform

/-!
# Graviterra — a single exceptional set works for the entire rational function field

The set is exact for exchanges preserving all joint ranks. For a given
ordinary scalar, either every nonconstant rational function of the shear
can be exchanged with it, or none can. The involution may depend on the
function as well as the scalar. No union of uncountably many null sets is used.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

omit [Module ℚ (V I u hu)] in
theorem comparison (j : ℕ) : action I u hu (Cubic.q j) =
    (j : AddMonoid.End (V I u hu)) := Cubic.q_scalar _ _

theorem comparison_old {D : Old (V I u hu)} (l : WithLinear D ℚ) (j : ℕ) :
    D.has (ScalarTerms.graph (action I u hu (Cubic.q j))) := by
  rw [comparison]
  have e : (fun x : V I u hu => (j : ℚ) • x) = ⇑(j : AddMonoid.End (V I u hu)) := by
    funext x
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  have h := l.scalar (j : ℚ)
  rwa [e] at h

def good (c : Dyadic.Field2) : Prop :=
  Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu) (action I u hu c)

theorem bad_countable : {c | ¬ good I u hu c}.Countable := by
  have h := ScalarJoint.small (experiment I u hu) (contains_observed I u hu).linear
    (comparison_old I u hu (contains_observed I u hu).linear)
    (ScalarGenerated.dense (data u hu (codes I)))
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using h

theorem good_iff (c : Dyadic.Field2) : good I u hu c ↔
    ∃ J, Motion (observed I u hu) (pairOp (shear I u hu) (action I u hu c)) J := by
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    swap_iff (experiment I u hu) (contains_observed I u hu).linear
      (comparison_old I u hu (contains_observed I u hu).linear) c

variable {z : RatFunc Dyadic.Field2}

theorem functions_agree (hz : CubicFunction.Nonconstant z) :
    Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu)
      (shearFunctions I u hu z) := by
  have a : Agrees (ranked (model I u hu)) (observed I u hu) (Cubic.orbit (shear I u hu) 0)
      (CubicFunction.orbit (shearFunctions I u hu) z 0) :=
    (experiment I u hu).agrees (shearFunctions_experiment I u hu hz)
  simp only [CubicFunction.orbit_zero,Cubic.orbit,pow_zero,pow_one] at a
  intro A B C _ _ _ P hp i o k
  exact a hp i o k

theorem functions_iff (hz : CubicFunction.Nonconstant z) (c : Dyadic.Field2) :
    good I u hu c ↔ ∃ J, Motion (observed I u hu)
      (pairOp (shearFunctions I u hu z) (action I u hu c)) J := by
  have sw := swap_iff (shearFunctions_experiment I u hu hz)
    (contains_observed I u hu).linear
    (comparison_old I u hu (contains_observed I u hu).linear) c
  rw [CubicFunction.orbit_zero] at sw
  rw [← sw]
  have a : Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu)
      (shearFunctions I u hu z) := functions_agree I u hu hz
  exact ⟨fun h => Agrees.trans (Agrees.symm a) h,fun h => Agrees.trans a h⟩

theorem uniform : ∃ bad : Set Dyadic.Field2, bad.Countable ∧
    ∀ (z : RatFunc Dyadic.Field2), CubicFunction.Nonconstant z → ∀ c,
      (c ∉ bad ↔ ∃ J, Motion (observed I u hu)
        (pairOp (shearFunctions I u hu z) (action I u hu c)) J) := by
  refine ⟨_,bad_countable I u hu,?_⟩
  intro z hz c
  exact not_not.trans (functions_iff I u hu hz c)

theorem functions_scores (hz : CubicFunction.Nonconstant z)
    {L J K : Type} [Fintype L] [Fintype J] [Fintype K] {P : Set (L → V I u hu)}
    (hp : (observed I u hu).has P) (i o : J → L) (k : K → L)
    (s : Finset Dyadic.Field2) :
    (∑ c ∈ s, |score (ranked (model I u hu)) P i o k (action I u hu c) -
      score (ranked (model I u hu)) P i o k (shearFunctions I u hu z)|) ≤
      (ranked (model I u hu)).G.d (select i '' P) := by
  have h := (shearFunctions_experiment I u hu hz).errors i o k hp s
  rw [CubicFunction.orbit_zero] at h
  exact h

#print axioms comparison_old
#print axioms bad_countable
#print axioms good_iff
#print axioms functions_agree
#print axioms functions_iff
#print axioms uniform
#print axioms functions_scores

end Graviterra.Gaussian
end

end ScalarUniform

section ScalarSamples

/-!
# Graviterra — a countable test with only ordinary integer samples

Only the indicated unary outputs and the finite base predicates are used.
For each width and predicate, check error sums on finite sets of ordinary
integers. No hidden operator occurs in the test. A single strict violation
excludes the candidate from the orbit with joint ranks.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarTable
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {X Y Z : V →+ V} {n : ℕ} {P : Set (Sorts Unit n → V)}

def sample (S : Space V κ) (P : Set (Sorts Unit n → V)) (b : Bool) (X : V →+ V) :=
  score S P enter (leave b) (fun _ : Unit => .inl ()) X

def Fits (S : Space V κ) (D : Old V) (f : ℕ → V →+ V) (X : V →+ V) : Prop :=
  ∀ {n : ℕ} {P : Set (Sorts Unit n → V)}, D.has P → ∀ (b : Bool) (s : Finset ℕ),
    (∑ j ∈ s, |sample S P b (f j) - sample S P b X|) ≤ S.G.d (select enter '' P)

theorem Fits.same {f : ℕ → V →+ V} (h : Fits S D f X) (g : Fits S D f Y)
    (hp : D.has P) (b : Bool) : sample S P b X = sample S P b Y :=
  unique_reference (fun j => sample S P b (f j)) id injective_id (h hp b) (g hp b)

theorem Fits.frozen {f : ℕ → V →+ V} (x : Fits S D f X) (y : Fits S D f Y)
    (T : Ranks H) (inc : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (hp : D.has P) (hz : D.has (ScalarTerms.graph Z)) :
    value S P X Z = value S P Y Z ∧ value S P Z X = value S P Z Y := by
  constructor
  · unfold value
    rw [← T.one (H.alg.observe (inc hp) hx (inc hz)),← T.one (H.alg.observe (inc hp) hy (inc hz)),
      first_eq,first_eq]
    exact x.same y (D.cap hp (D.test hz true)) false
  unfold value
  rw [← T.one (H.alg.observe (inc hp) (inc hz) hx),← T.one (H.alg.observe (inc hp) (inc hz) hy),
    second_eq,second_eq]
  exact x.same y (D.cap hp (D.test hz false)) true

variable (M : Setup H D C q U) {A : Old V} (sub : Contains A D)
include M sub

theorem fits_of_agrees (h : Agrees S D (U 0) X) : Fits S A (C ∘ q) X := by
  classical
  intro n P hp b s
  have eq : sample S P b (U 0) = sample S P b X :=
    h (sub hp) enter (leave b) (fun _ : Unit => .inl ())
  rw [← eq]
  have e := M.errors enter (leave b) (fun _ : Unit => .inl ()) (sub hp) (s.image q)
  rw [Finset.sum_image M.inj.injOn] at e
  exact e

theorem ground : Fits S A (C ∘ q) (U 0) :=
  fits_of_agrees M sub (Agrees.refl _ _ _)

theorem fits_swap (oldq : ∀ j, A.has (ScalarTerms.graph (C (q j))))
    {c : E} (a : Fits S A (C ∘ q) (C c)) :
    SameRanks S A (pairOp (U 0) (C c)) := by
  intro n P hp
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hh (j) := Fits.frozen (ground M sub) a M.ranks
    (fun {_} [_] {_} h => M.old (sub h)) hu (M.ordinary.has c) hp (oldq j)
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  apply ScalarSquare.exchange _ _ (2 * (n : ℝ)) (2 * (n : ℝ))
    (fun i => value S P (C (q i)) (C c)) (fun i => value S P (C c) (C (q i)))
    (fun i j => value S P (C (q i)) (C (q j))) (fun m => (outer M (sub hp) c m).1)
    (fun m => (outer M (sub hp) c m).2)
  · intro j m
    rw [← (hh j).2]
    exact (outer M (sub hp) (q j) m).2
  intro j m
  rw [← (hh j).1]
  exact (outer M (sub hp) (q j) m).1

theorem dense_swap (approx : ∀ {m : ℕ} {Q : Set (Sorts Unit m → V)}, D.has Q →
    ScalarClosed.Approximated S A Q) {c : E} (small : SameRanks S A (pairOp (U 0) (C c))) :
    SameRanks S D (pairOp (U 0) (C c)) := by
  intro n P hp
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨Q,hq,d⟩ := approx hp _ (half_pos pos)
  have ht : value S Q (U 0) (C c) = value S Q (C c) (U 0) := small hq
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have l := lipschitz M.ranks hu (M.ordinary.has c) (M.old hp) (M.old (sub hq))
  have r := lipschitz M.ranks (M.ordinary.has c) hu (M.old hp) (M.old (sub hq))
  rw [ht] at l
  rw [abs_sub_comm] at r
  exact (not_lt_of_ge ((abs_sub_le _ _ _).trans (add_le_add l r))) (by linarith only [d])

#print axioms Fits.same
#print axioms Fits.frozen
#print axioms fits_of_agrees
#print axioms ground
#print axioms fits_swap
#print axioms dense_swap

end Graviterra.ScalarJoint
end

end ScalarSamples

section ScalarGaussianTests

/-!
# Graviterra — an exact countable family of inequalities for the ordinary scalars

Use only finite formulas in the original countable catalogue, with
rational operations and partial frame selectors. Each inequality compares
a unary response of the proposed scalar to finitely many responses of
integer multipliers. The entries are ranks in the limiting geometry.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def testsBase := ScalarGenerated.fragment (sensors u hu (codes I))

def testsAt (n : ℕ) :=
  {P : Set (Sorts Unit n → V I u hu) // (testsBase I u hu).has P}

instance countable_tests (n : ℕ) : Countable (testsAt I u hu n) :=
  (ScalarSyntax.finite_countable (ScalarGenerated.expanded (sensors u hu (codes I))) _).to_subtype

abbrev Test := (Σ n, testsAt I u hu n) × Bool × Finset ℕ

theorem tests_countable : Countable (Test I u hu) := by infer_instance

def passes (c : Dyadic.Field2) (t : Test I u hu) : Prop :=
  let P := t.1.2.val
  let r := sample (ranked (model I u hu)) P t.2.1
  (∑ j ∈ t.2.2, |r (j : AddMonoid.End (V I u hu)) - r (action I u hu c)|) ≤
    (ranked (model I u hu)).G.d (select enter '' P)

theorem tests_in : ScalarJoint.Contains (testsBase I u hu) (observed I u hu) :=
  fun {_} [_] {_} hp => ScalarClosed.into (ranks _) (ScalarGenerated.inside
    (data u hu (codes I))) hp

theorem pass_iff (c : Dyadic.Field2) :
    (∀ t, passes I u hu c t) ↔ Fits (ranked (model I u hu)) (testsBase I u hu)
      ((fun a => action I u hu a) ∘ Cubic.q) (action I u hu c) := by
  have he : ((fun a => (action I u hu a : V I u hu →+ V I u hu)) ∘ Cubic.q) =
      (fun j => ((j : ℕ) : AddMonoid.End (V I u hu))) := funext (comparison I u hu)
  erw [he]
  constructor
  · intro h n P hp b s
    exact h (⟨n,⟨P,hp⟩⟩,b,s)
  intro f t
  exact f t.1.2.property t.2.1 t.2.2

theorem test_iff (c : Dyadic.Field2) :
    good I u hu c ↔ ∀ t, passes I u hu c t := by
  rw [pass_iff]
  have eq : Cubic.orbit (shear I u hu) 0 = shear I u hu := by simp [Cubic.orbit]
  unfold good
  rw [← eq]
  constructor
  · exact fun a => fits_of_agrees (experiment I u hu) (tests_in I u hu) a
  intro f
  have li := (contains_observed I u hu).linear
  apply (ScalarJoint.same_iff (experiment I u hu) li (comparison_old I u hu li) c).mp
  apply dense_swap (experiment I u hu) (tests_in I u hu) (fun h => h.2)
  exact fits_swap (experiment I u hu) (tests_in I u hu)
    (comparison_old I u hu (ScalarGenerated.laws (sensors u hu (codes I)))) f

theorem finite_obstruction (c : Dyadic.Field2) :
    (¬ ∃ J, Motion (observed I u hu) (pairOp (shear I u hu) (action I u hu c)) J) ↔
      ∃ t, ¬ passes I u hu c t := by
  rw [← good_iff,test_iff,not_forall]

theorem test_functions {z : RatFunc Dyadic.Field2} (hz : CubicFunction.Nonconstant z)
    (c : Dyadic.Field2) :
    (∀ t, passes I u hu c t) ↔ ∃ J, Motion (observed I u hu)
      (pairOp (shearFunctions I u hu z) (action I u hu c)) J :=
  (test_iff I u hu c).symm.trans (functions_iff I u hu hz c)

#print axioms tests_countable
#print axioms tests_in
#print axioms pass_iff
#print axioms test_iff
#print axioms finite_obstruction
#print axioms test_functions

end Graviterra.Gaussian
end

end ScalarGaussianTests

section ScalarSevenExact

/-!
# Graviterra — exact completed exchange for the seven-reading model

One countable family of tests characterizes the ordinary scalars admitting
the joint rank symmetry. Every successful parameter gives the original
solution, now on the entire closed diagram with both graphs adjoined.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Set Hat Shear ScalarTerms ScalarTable ScalarJoint

theorem motion_interchange {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
    {X Y : Space S →+ Space S} {J : Space S ≃ₗ[ℚ] Space S}
    (h : Motion D (pairOp X Y) J) : Interchange D X Y J := by
  refine ⟨h.twice,h.exchange false,h.exchange true,?_⟩
  intro I _ P hp v
  have e : (fun u => J ∘ u) '' P = P := h.fixed hp
  constructor
  · exact fun hv => e.subset ⟨_,hv,rfl⟩
  intro hm
  obtain ⟨u,hu,he⟩ := e.symm.subset hm
  have eq : u = v := funext fun i => J.injective (congrFun he i)
  exact eq ▸ hu

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {c : Dyadic.Field2} {J : V I u hu ≃ₗ[ℚ] V I u hu}

theorem motion_witness
    (h : Motion (observed I u hu) (pairOp (shear I u hu) (action I u hu c)) J) :
    Witness u hu (codes I) c J := by
  have t := motion_interchange h
  exact ⟨t,fun e => t.commutes (has_frame u hu (codes I) e),
    obstruction I u hu c J.toEquiv t.forward⟩

namespace Seven
section
variable [Module ℚ (W u hu)] {g : W u hu ≃ₗ[ℚ] W u hu}

abbrev Symmetry (c : Dyadic.Field2) (g : W u hu ≃ₗ[ℚ] W u hu) :=
  Motion (observed Γ u hu) (pairOp (U u hu) (M u hu c)) g

theorem solution (h : Symmetry u hu c g) : Solution u hu c g := by
  have hj := motion_witness u hu h
  refine ⟨hj.twice,hj.forward,hj.backward,Witness.left_commute u hu hj,?_,?_,
    reversal u hu hj,hj.moved,no_partner_graph u hu hj⟩
  · exact fun B p K _ => hj.setwise (contains_reports u hu B p K)
  exact fun {_} [_] {_} hp => old_fixed u hu hj hp

theorem exchange_iff (c : Dyadic.Field2) :
    (∀ t, passes Γ u hu c t) ↔ ∃ j, Solution u hu c j ∧ Symmetry u hu c j := by
  rw [← test_iff,good_iff]
  exact ⟨fun ⟨g,hg⟩ => ⟨g,solution u hu hg,hg⟩,fun ⟨g,_,hg⟩ => ⟨g,hg⟩⟩

theorem isometry {K : Type} [Fintype K] {P Q : Set (K → W u hu)}
    (h : Symmetry u hu c g)
    (hp : Full (ambient (model Γ u hu)) (observed Γ u hu) (pairOp (U u hu) (M u hu c)) P)
    (hq : Full (ambient (model Γ u hu)) (observed Γ u hu) (pairOp (U u hu) (M u hu c)) Q) :
    gap (renamed g P) (renamed g Q) = gap P Q := by
  have hr : SameRanks (ranked (model Γ u hu)) (observed Γ u hu)
      (pairOp (U u hu) (M u hu c)) := (same_iff_motion (experiment Γ u hu).old
    (contains_observed Γ u hu).linear
    (has_graph _ (stageShear Γ u hu)) (Dyadic.arithmetic (dyadic Γ u hu) c)).mpr ⟨g,h⟩
  apply Motion.isometry _ h hp hq
  refine ⟨(experiment Γ u hu).old,?_,hr⟩
  rintro (_|_)
  · exact has_graph _ (stageShear Γ u hu)
  exact Dyadic.arithmetic (dyadic Γ u hu) c

end

theorem exact_exchange :
    let _ := scalars Γ u hu
    Fintype.card Γ = 168 ∧ Countable (Test Γ u hu) ∧
    {c | ∃ t, ¬ passes Γ u hu c t}.Countable ∧
    ∀ c, Gap (ranked (model Γ u hu)) (M u hu c) (U u hu) ∧
      ((∀ t, passes Γ u hu c t) ↔ ∃ j, Solution u hu c j ∧ Symmetry u hu c j) ∧
      ∀ z, CubicFunction.Nonconstant z →
        ((∀ t, passes Γ u hu c t) ↔ ∃ j, Motion (observed Γ u hu)
          (pairOp (shearFunctions Γ u hu z) (M u hu c)) j) := by
  let _ := scalars Γ u hu
  refine ⟨Binary.order,tests_countable Γ u hu,?_,fun c =>
    ⟨ordinary_gap Γ u hu c,exchange_iff u hu c,fun _ hz => test_functions Γ u hu hz c⟩⟩
  apply (bad_countable Γ u hu).mono
  rintro c ⟨t,ht⟩ hc
  exact ht ((test_iff Γ u hu c).mp hc t)

#print axioms motion_interchange
#print axioms motion_witness
#print axioms solution
#print axioms exchange_iff
#print axioms isometry
#print axioms exact_exchange

end Seven
end Graviterra.Gaussian
end

end ScalarSevenExact

section ScalarOrbitCriterion

/-!
# Graviterra — vector conjugacy is exactly the completed exchange test

A subdiagram can be chosen before running the criterion. An embedding
in one direction implies the existence of a rational linear involution
preserving all ranks of the joint completion. The embedding itself need
not extend to that involution.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Function Hat Gaussian ScalarTerms ScalarTable ScalarJoint
variable {S : Hat.System} [Module ℚ (Space S)] {D A : Old (Space S)}
  {X Y : Space S →+ Space S}
  {E : Type} {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}

theorem embed_of_same (h : SameOldOrbit D X Y) : Embeds D Y X := by
  obtain ⟨g,he,hg⟩ := SameOldOrbit.symm h
  exact ⟨g,he,hg⟩

variable (M : Setup (ambient S) D C q U)
include M
omit [Module ℚ (Space S)] in
theorem narrower (sub : ScalarJoint.Contains A D) : Setup (ambient S) A C q U := by
  refine ⟨M.ranks,fun {_} [_] {_} hp => M.old (sub hp),M.inj,M.ordinary,M.joint,M.commute,
    fun c {_} [_] {_} hp => M.keepC c (sub hp),
    fun j {_} [_] {_} hp => M.keepU j (sub hp),?_⟩
  intro j
  obtain ⟨L,hl,h,hu,hc⟩ := M.orbit j
  exact ⟨L,hl,fun {_} [_] {_} hp => h (sub hp),hu,hc⟩

variable (l : WithLinear D ℚ) (cl : ScalarGenerated.Closed (ambient S) D)
  (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))

include l cl oldq

theorem orbit_iff (c : E) :
    SameOldOrbit D (U 0) (C c) ↔ Agrees (ranked S) D (U 0) (C c) := by
  constructor
  · intro h
    exact of_embedding M l cl (M.ordinary.has c) (embed_of_same h)
  intro a
  obtain ⟨j,hj⟩ := (swap_iff M l oldq c).mp a
  exact (motion_interchange hj).orbit

theorem embedding_iff (c : E) :
    Embeds D (C c) (U 0) ↔ Agrees (ranked S) D (U 0) (C c) :=
  ⟨fun h => of_embedding M l cl (M.ordinary.has c) h,
    fun a => embed_of_same ((orbit_iff M l cl oldq c).mpr a)⟩

theorem avoids_iff (c : E) :
    Avoids D (C c) ↔ Agrees (ranked S) D (U 0) (C c) := by
  constructor
  · intro a
    exact agrees M.old cl (admissible M l) ⟨M.ordinary.has c,M.keepC c,a⟩
  intro h
  exact Embeds.avoids ((embedding_iff M l cl oldq c).mpr h) (admissible M l).avoids

theorem upgrade (c : E) :
    Embeds D (C c) (U 0) ↔ ∃ J, Motion D (pairOp (U 0) (C c)) J :=
  (embedding_iff M l cl oldq c).trans (swap_iff M l oldq c)

theorem exact_orbit (c : E) :
    SameOldOrbit D (U 0) (C c) ↔ ∃ J, Motion D (pairOp (U 0) (C c)) J :=
  (orbit_iff M l cl oldq c).trans (swap_iff M l oldq c)

#print axioms narrower
#print axioms orbit_iff
#print axioms embedding_iff
#print axioms avoids_iff
#print axioms upgrade
#print axioms exact_orbit

end Graviterra.ScalarChain
end

end ScalarOrbitCriterion

section ScalarVectorOrbit

/-!
# Graviterra — an exact criterion on the original Gaussian vectors

For an ordinary target, plain similarity over the observed predicates
already decides whether full joint rank exchange exists. Even the
one-way map in the direction from the ordinary scalar to the shear
suffices. No rank premise on that map occurs in the statement.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint ScalarChain
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem orbit_iff_good (c : Dyadic.Field2) :
    SameOldOrbit (observed I u hu) (shear I u hu) (action I u hu c) ↔ good I u hu c := by
  have H := contains_observed I u hu
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    ScalarChain.orbit_iff (experiment I u hu) H.linear H.rankClosed
      (comparison_old I u hu H.linear) c

theorem embedding_iff_good (c : Dyadic.Field2) :
    Embeds (observed I u hu) (action I u hu c) (shear I u hu) ↔ good I u hu c := by
  have H := contains_observed I u hu
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    ScalarChain.embedding_iff (experiment I u hu) H.linear H.rankClosed
      (comparison_old I u hu H.linear) c

theorem avoids_iff_good (c : Dyadic.Field2) :
    Avoids (observed I u hu) (action I u hu c) ↔ good I u hu c := by
  have H := contains_observed I u hu
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    ScalarChain.avoids_iff (experiment I u hu) H.linear H.rankClosed
      (comparison_old I u hu H.linear) c

theorem functions_orbit_iff {z : RatFunc Dyadic.Field2} (hz : CubicFunction.Nonconstant z)
    (c : Dyadic.Field2) : SameOldOrbit (observed I u hu)
      (shearFunctions I u hu z) (action I u hu c) ↔ good I u hu c := by
  have h := shearFunctions_like_shear I u hu hz
  rw [← orbit_iff_good]
  exact ⟨fun e => h.trans e,fun e => h.symm.trans e⟩

namespace Seven
section
variable [Module ℚ (W u hu)]

theorem solution_orbit {c : Dyadic.Field2} {j : W u hu ≃ₗ[ℚ] W u hu}
    (h : Solution u hu c j) : SameOldOrbit (observed Γ u hu) (U u hu) (M u hu c) := by
  refine ⟨j,h.forward,?_⟩
  intro K _ P hp v
  have e := (h.roles.same hp).2.1
  constructor
  · exact fun hv => e.subset ⟨v,hv,rfl⟩
  intro hm
  obtain ⟨w,hw,eq⟩ := e.symm.subset hm
  have : w = v := funext fun i => j.injective (congrFun eq i)
  exact this ▸ hw

theorem solution_iff (c : Dyadic.Field2) :
    (∃ j, Solution u hu c j) ↔ good Γ u hu c := by
  constructor
  · rintro ⟨j,hj⟩
    exact (orbit_iff_good Γ u hu c).mp (solution_orbit u hu hj)
  intro h
  obtain ⟨j,hj⟩ := (good_iff Γ u hu c).mp h
  exact ⟨j,solution u hu hj⟩

end

theorem exact_vectors :
    let _ := scalars Γ u hu
    {c | ¬ SameOldOrbit (observed Γ u hu) (U u hu) (M u hu c)}.Countable ∧
    ∀ c, let D := observed Γ u hu
      let A := M u hu c
      let H := U u hu
      (SameOldOrbit D H A ↔ good Γ u hu c) ∧
      (Embeds D A H ↔ good Γ u hu c) ∧
      (Avoids D A ↔ good Γ u hu c) ∧
      ((∀ t, passes Γ u hu c t) ↔ good Γ u hu c) ∧
      ((∃ j, Solution u hu c j) ↔ good Γ u hu c) ∧
      ((∃ j, Symmetry u hu c j) ↔ good Γ u hu c) := by
  let _ := scalars Γ u hu
  refine ⟨(bad_countable Γ u hu).mono ?_,fun c =>
    ⟨orbit_iff_good Γ u hu c,embedding_iff_good Γ u hu c,avoids_iff_good Γ u hu c,
      (test_iff Γ u hu c).symm,solution_iff u hu c,(good_iff Γ u hu c).symm⟩⟩
  exact fun c h g => h ((orbit_iff_good Γ u hu c).mpr g)

#print axioms orbit_iff_good
#print axioms embedding_iff_good
#print axioms avoids_iff_good
#print axioms functions_orbit_iff
#print axioms solution_orbit
#print axioms solution_iff
#print axioms exact_vectors

end Seven
end Graviterra.Gaussian
end

end ScalarVectorOrbit

section ScalarLocalField

/-!
# Graviterra — every tuple modulo a named predicate detects a field

The field action need only preserve the old diagram. At a fixed class
the predictable coefficients form a subfield containing all globally
visible coefficients. The definition uses endomorphisms of the old
diagram only. No measurable disintegration enters the construction.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} [Module ℚ (Space S)] {J : Type} [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {E : Type} [Field E] {f : E →+* AddMonoid.End (Space S)}

structure Context (D : Old (Space S)) (f : E →+* AddMonoid.End (Space S)) : Prop where
  inside : InAmbient (ambient S) D
  linear : WithLinear D ℚ
  closed : ScalarGenerated.Closed (ambient S) D
  keep : ∀ c, Preserves D (f c)

variable (H : Context D f) (hz : D.has Z)
include H hz

omit [Fintype J] hz in
theorem mul_mem {T : Module.End ℚ (Space S)} (ht : EndPreserves D T) {a b : E}
    (ha : Predicts D Z v (f a)) (hb : T ∘ (f b ∘ v) ∈ Z) :
    T ∘ (f (a*b) ∘ v) ∈ Z := by
  rw [mul_comm,map_mul]
  exact ha _ (comp_keeps ht (H.keep b)) hb

theorem add_mem {T : Module.End ℚ (Space S)} {a b : E}
    (ha : T ∘ (f a ∘ v) ∈ Z) (hb : T ∘ (f b ∘ v) ∈ Z) :
    T ∘ (f (a+b) ∘ v) ∈ Z := by
  have e : T ∘ (f (a+b) ∘ v) = T ∘ (f a ∘ v) + T ∘ (f b ∘ v) := by
    rw [map_add]
    exact funext fun _ => map_add T _ _
  rw [e]
  have o := H.inside hz
  simpa only [zero_sub,sub_neg_eq_add] using
    (ambient S).diff o ha ((ambient S).diff o ((ambient S).zero o) hb)

theorem zero_mem (T : Module.End ℚ (Space S)) (v : J → Space S) :
    T ∘ (f 0 ∘ v) ∈ Z := by
  have e : T ∘ (f 0 ∘ v) = 0 := by
    rw [_root_.map_zero]
    exact funext fun _ => T.map_zero
  rw [e]
  exact (ambient S).zero (H.inside hz)

def field (v : J → Space S) : Subfield E where
  carrier := {a | Predicts D Z v (f a)}
  zero_mem' := fun T _ _ => zero_mem H hz T v
  one_mem' := by
    rw [mem_ofPred_eq,map_one]
    exact fun _ _ h => h
  add_mem' := fun {_ _} ha hb T ht h => add_mem H hz (ha T ht h) (hb T ht h)
  neg_mem' := by
    intro a ha T ht h
    have e : T ∘ (f (-a) ∘ v) = 0 - T ∘ (f a ∘ v) := by
      rw [map_neg,zero_sub]
      exact funext fun _ => map_neg T _
    erw [e]
    exact (ambient S).diff (H.inside hz) ((ambient S).zero (H.inside hz)) (ha T ht h)
  mul_mem' := fun {_ _} ha hb T ht h => mul_mem H ht ha (hb T ht h)
  inv_mem' := by
    intro a ha
    by_cases z : a = 0
    · rwa [z,inv_zero,← z]
    refine Predicts.inverse H.inside H.linear H.closed hz (H.keep a) (H.keep a⁻¹) ?_ ha
    intro x
    change (f a⁻¹ * f a) x = x
    rw [← map_mul,inv_mul_cancel₀ z,map_one]
    rfl

theorem mem_field (a : E) : a ∈ field H hz v ↔ Predicts D Z v (f a) := Iff.rfl

theorem coefficients_le (v : J → Space S) : coefficients f D ≤ field H hz v := by
  intro a ha T ht h
  have e : T ∘ (f a ∘ v) = f a ∘ (T ∘ v) := funext fun j => ha T ht (v j)
  erw [e]
  exact H.keep a hz _ h

theorem avoids_excludes {a : E} (h : Avoids D (f a)) (hv : v ∉ Z) :
    a ∉ field H hz v :=
  fun ha => hv (vanishes H.inside H.linear H.closed hz h ha)

#print axioms field
#print axioms mem_field
#print axioms coefficients_le
#print axioms avoids_excludes

end Graviterra.ScalarLocal
end

end ScalarLocalField

section ScalarLocalExtension

/-!
# Graviterra — finite extensions are detected on enlarged tuples

Take finitely many generators of an algebra as a vector space. Apply each
generator to the original tuple. An old endomorphism killing this enlarged
tuple modulo Z kills the entire algebra orbit there, including every product.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} [Module ℚ (Space S)] {J : Type} [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {E : Type} [Field E] {f : E →+* AddMonoid.End (Space S)}
  (H : Context D f) (hz : D.has Z)

def annihilator (v : J → Space S) {T : Module.End ℚ (Space S)}
    (ht : EndPreserves D T) : Submodule (field H hz v) E where
  carrier := {b | T ∘ (f b ∘ v) ∈ Z}
  zero_mem' := zero_mem H hz T v
  add_mem' := fun ha hb => add_mem H hz ha hb
  smul_mem' := by
    intro a b hb
    rw [Algebra.smul_def]
    exact mul_mem H ht (a := a.val) (b := b) a.property hb

def product (Z : Set (J → Space S)) (L : Type) : Set (L × J → Space S) :=
  {x | ∀ t : L, (fun j => x (t,j)) ∈ Z}

omit [Module ℚ (Space S)] in
theorem product_old (hz : D.has Z) (L : Type) [Fintype L] :
    D.has (product Z L) :=
  D.all _ (fun t => D.pull (fun j => (t,j)) hz)

include H hz

theorem enlarge (hv : v ∉ Z) (A : Subalgebra (field H hz v) E)
    (h : A.toSubmodule.FG) :
    ∃ (L : Type) (_ : Fintype L) (P : Set (L → Space S)) (hp : D.has P)
      (w : L → Space S), w ∉ P ∧ ∀ a ∈ A, a ∈ field H hp w := by
  classical
  obtain ⟨s,hs⟩ := h
  let w := fun p : ↥s × J => f p.1.val (v p.2)
  let P := product Z ↥s
  have hp : D.has P := product_old hz _
  have all (T : Module.End ℚ (Space S)) (ht : EndPreserves D T)
      (hw : T ∘ w ∈ P) : A.toSubmodule ≤ annihilator H hz v ht := by
    rw [← hs,Submodule.span_le]
    exact fun b hb => hw ⟨b,hb⟩
  refine ⟨_,inferInstance,P,hp,w,?_,?_⟩
  · intro hw
    have hi : EndPreserves D (LinearMap.id : Module.End ℚ (Space S)) :=
      fun {_} [_] {_} _ _ h => h
    have ho : LinearMap.id ∘ (f 1 ∘ v) ∈ Z := all _ hi hw A.one_mem
    rw [map_one] at ho
    exact hv ho
  intro a ha T ht hw t
  have hs' : t.val ∈ A := by
    change t.val ∈ A.toSubmodule
    rw [← hs]
    exact Submodule.subset_span t.property
  have h' : T ∘ (f (a*t.val) ∘ v) ∈ Z := all T ht hw (A.mul_mem ha hs')
  rw [map_mul] at h'
  exact h'

theorem algebraic_prediction (hv : v ∉ Z) {a : E} (ha : IsAlgebraic (field H hz v) a) :
    ∃ (L : Type) (_ : Fintype L) (P : Set (L → Space S)) (_ : D.has P)
      (w : L → Space S), w ∉ P ∧ Predicts D P w (f a) := by
  obtain ⟨L,hl,P,hp,w,hw,h⟩ :=
    enlarge H hz hv _ (isAlgebraic_iff_isIntegral.mp ha).fg_adjoin_singleton
  exact ⟨L,hl,P,hp,w,hw,h a (Algebra.subset_adjoin rfl)⟩

theorem avoids_transcendental (hv : v ∉ Z) {a : E} (ha : Avoids D (f a)) :
    Transcendental (field H hz v) a := by
  intro alg
  obtain ⟨L,hl,P,hp,w,hw,h⟩ := algebraic_prediction H hz hv alg
  exact hw (vanishes H.inside H.linear H.closed hp ha h)

#print axioms annihilator
#print axioms enlarge
#print axioms algebraic_prediction
#print axioms avoids_transcendental

end Graviterra.ScalarLocal
end

end ScalarLocalExtension

section ScalarLocalClosure

/-!
# Graviterra — the obstruction is closed under algebraic dependence on one point

Through each excluded scalar a passes the relative algebraic closure
of the visible field with a adjoined. Every point of this field is
excluded. This makes no assertion that two different excluded scalars
generate an excluded field together.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {E : Type} [Field E] {a b : E}

def through (B : Subfield E) (a : E) : Subfield E := Subfield.closure (insert a (B : Set E))

theorem through_le {B K : Subfield E} (h : B ≤ K) (ha : a ∈ K) :
    through B a ≤ K := Subfield.closure_le.mpr (insert_subset ha h)

theorem through_point (B : Subfield E) (a : E) : a ∈ through B a :=
  Subfield.subset_closure (mem_insert _ _)

theorem through_base (B : Subfield E) (a : E) : B ≤ through B a :=
  fun _ hb => Subfield.subset_closure (mem_insert_of_mem _ hb)

theorem algebraic_of_mem {K : Subfield E} (ha : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (⟨a,ha⟩ : K)

theorem ascend {K L : Subfield E} (h : K ≤ L) (ha : IsAlgebraic K a) : IsAlgebraic L a := by
  let : Algebra K L := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower K L E := .of_algebraMap_eq fun _ => rfl
  exact ha.tower_top L

def relative (K : Subfield E) := (algebraicClosure K E).toSubfield

theorem mem_relative {K : Subfield E} : a ∈ relative K ↔ IsAlgebraic K a :=
  mem_algebraicClosure_iff

theorem relative_closed (K : Subfield E) : relative (relative K) = relative K := by
  apply le_antisymm
  · intro x hx
    have hi : x ∈ algebraicClosure (algebraicClosure K E) E := hx
    rw [algebraicClosure.algebraicClosure_eq_bot] at hi
    obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp hi
    exact hy ▸ (show algebraMap (algebraicClosure K E) E y ∈ relative K from y.property)
  exact fun _ hx => mem_relative.mpr (algebraic_of_mem hx)

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {f : E →+* AddMonoid.End (Space S)} (H : Context D f)
include H

theorem criterion_field (a : E) : Avoids D (f a) ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)} (hz : D.has Z)
      (v : J → Space S), v ∉ Z → Transcendental (field H hz v) a := by
  refine ⟨fun h {_} [_] {_} hz _ hv => avoids_transcendental H hz hv h,?_⟩
  intro h
  apply (criterion H.inside H.linear H.closed).mpr
  intro J _ Z hz v p
  by_contra hv
  exact h hz v hv (algebraic_of_mem ((mem_field H hz a).mpr p))

theorem obstruction {a : E} (ha : ¬ Avoids D (f a)) :
    ∃ K : Subfield E, coefficients f D ≤ K ∧ a ∈ K ∧
      ∀ b, IsAlgebraic K b → ¬ Avoids D (f b) := by
  have h := criterion H.inside H.linear H.closed (X := f a)
  rw [h] at ha
  push Not at ha
  obtain ⟨J,inst,Z,hz,v,p,hv⟩ := ha
  exact ⟨field H hz v,coefficients_le H hz v,p,
    fun _ alg free => avoids_transcendental H hz hv free alg⟩

theorem dependent {a b : E} (ha : ¬ Avoids D (f a))
    (hb : IsAlgebraic (through (coefficients f D) a) b) : ¬ Avoids D (f b) := by
  obtain ⟨K,base,h,obs⟩ := obstruction H ha
  exact obs b (ascend (through_le base h) hb)

theorem description :
    {a | ¬ Avoids D (f a)} =
      ⋃ a : {a | ¬ Avoids D (f a)}, (relative (through (coefficients f D) a.val) : Set E) := by
  ext b
  rw [mem_iUnion]
  exact ⟨fun h => ⟨⟨b,h⟩,mem_relative.mpr (algebraic_of_mem (through_point _ b))⟩,
    fun ⟨a,h⟩ => dependent H a.property (mem_relative.mp h)⟩

#print axioms ascend
#print axioms relative_closed
#print axioms criterion_field
#print axioms obstruction
#print axioms dependent
#print axioms description

end Graviterra.ScalarLocal
end

end ScalarLocalClosure

section ScalarLocalIntersection

/-!
# Graviterra — global coefficients are the intersection of the local fields

For the intersection it suffices to consider a single input coordinate
and the zero subspace. Preserving the kernels of old endomorphisms
implies commuting with every old involution, by its two eigenspaces.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {f : E →+* AddMonoid.End (Space S)}

theorem kernel_iff (hd : InAmbient (ambient S) D) (Y : End S) :
    (∀ T ∈ endRing hd, ∀ x, T x = 0 → T (Y x) = 0) ↔ CommutesWith D ℚ Y := by
  constructor
  · intro h
    apply (centralizer hd Y).mp
    intro g hg he
    have a : (1-g) * Y * (1+g) = 0 := by
      apply LinearMap.ext
      intro x
      apply h (1-g) ((endRing hd).sub_mem (endRing hd).one_mem hg)
      have eq : (1-g)*(1+g) = 0 := by
        rw [sub_mul,one_mul,mul_add,mul_one,he,add_comm,sub_self]
      exact DFunLike.congr_fun eq x
    have b : (1+g) * Y * (1-g) = 0 := by
      apply LinearMap.ext
      intro x
      apply h (1+g) ((endRing hd).add_mem (endRing hd).one_mem hg)
      have eq : (1+g)*(1-g) = 0 := by
        rw [add_mul,one_mul,mul_sub,mul_one,he]
        abel
      exact DFunLike.congr_fun eq x
    change Y*g = g*Y
    apply sub_eq_zero.mp
    apply no_two S
    calc
      _ = (1-g)*Y*(1+g) - (1+g)*Y*(1-g) := by noncomm_ring
      _ = 0 := by rw [a,b,sub_self]
  intro h T ht x hx
  rw [h T ht,hx,Y.map_zero]

variable (H : Context D f)
include H

theorem unary_intersection (a : E) :
    a ∈ coefficients f D ↔
      ∀ x : Space S, x ≠ 0 → a ∈ field H (bot_has D) (fun _ : Unit => x) := by
  refine ⟨fun ha _ _ => coefficients_le H _ _ ha,?_⟩
  intro h
  apply (kernel_iff H.inside (asLinear (f a))).mp
  intro T ht x hx
  by_cases z : x = 0
  · rw [z,LinearMap.map_zero,LinearMap.map_zero]
  have hh : Predicts D {0} (fun _ : Unit => x) (f a) := h x z
  exact congrFun (show T ∘ (f a ∘ (fun _ : Unit => x)) = 0 from
    hh T ht (show T ∘ (fun _ : Unit => x) = 0 from funext fun _ => hx)) ()

theorem intersection (a : E) : a ∈ coefficients f D ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)} (hz : D.has Z)
      (v : J → Space S), v ∉ Z → a ∈ field H hz v := by
  refine ⟨fun ha {_} [_] {_} hz v _ => coefficients_le H hz v ha,?_⟩
  intro h
  apply (unary_intersection H a).mpr
  exact fun x hx => h _ _ (fun e => hx (congrFun (show (fun _ : Unit => x) = 0 from e) ()))

theorem global_transcendental {a : E} (h : Avoids D (f a)) :
    Transcendental (coefficients f D) a := by
  let _ := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  let v := fun _ : Unit => x
  have hv : v ∉ ({0} : Set (Unit → Space S)) := fun e => hx (congrFun (show v = 0 from e) ())
  exact fun alg => avoids_transcendental H (bot_has D) hv h (ascend (coefficients_le H _ v) alg)

def LocalAlgebraic (H : Context D f) : Prop :=
  ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)} (hz : D.has Z)
    (v : J → Space S), v ∉ Z → field H hz v ≤ relative (coefficients f D)

theorem collapse : LocalAlgebraic H ↔
    ∀ a, Avoids D (f a) ↔ Transcendental (coefficients f D) a := by
  constructor
  · intro hl a
    refine ⟨global_transcendental H,?_⟩
    intro tr
    apply (criterion H.inside H.linear H.closed).mpr
    intro J _ Z hz v p
    by_contra hv
    exact tr (mem_relative.mp (hl hz v hv p))
  intro h J _ Z hz v hv a ha
  apply mem_relative.mpr
  by_contra ht
  exact avoids_excludes H hz ((h a).mpr ht) hv ha

#print axioms kernel_iff
#print axioms unary_intersection
#print axioms intersection
#print axioms global_transcendental
#print axioms collapse

end Graviterra.ScalarLocal
end

end ScalarLocalIntersection

section ScalarLocalApplied

/-!
# Graviterra — visible scalars and exceptional scalars on the Gaussian space

Universal local predictability is global visibility. Existential local
predictability is failure of vector conjugacy to the shear. The second
locus is a countable union of relatively algebraically closed subfields,
each containing the first.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarLocal
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem context : Context (observed I u hu) (action I u hu) :=
  ⟨(experiment I u hu).old,(contains_observed I u hu).linear,
    (contains_observed I u hu).rankClosed,(experiment I u hu).keepC⟩

def exceptional := {a | ¬ good I u hu a}

theorem exceptional_iff (a : Dyadic.Field2) : a ∈ exceptional I u hu ↔
    ¬ Avoids (observed I u hu) (action I u hu a) :=
  (avoids_iff_good I u hu a).symm.not

theorem exceptional_iff_orbit (a : Dyadic.Field2) : a ∈ exceptional I u hu ↔
    ¬ SameOldOrbit (observed I u hu) (shear I u hu) (action I u hu a) :=
  (orbit_iff_good I u hu a).symm.not

theorem visible_intersection (a : Dyadic.Field2) : a ∈ visible I u hu ↔
    ∀ x : V I u hu, x ≠ 0 →
      a ∈ field (context I u hu) (bot_has (observed I u hu)) (fun _ : Unit => x) :=
  unary_intersection (context I u hu) a

theorem visible_all (a : Dyadic.Field2) : a ∈ visible I u hu ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : (observed I u hu).has Z)
      (v : J → V I u hu), v ∉ Z → a ∈ field (context I u hu) hz v :=
  ScalarLocal.intersection (context I u hu) a

theorem exceptional_some (a : Dyadic.Field2) : a ∈ exceptional I u hu ↔
    ∃ (J : Type) (_ : Fintype J) (Z : Set (J → V I u hu)) (hz : (observed I u hu).has Z)
      (v : J → V I u hu), v ∉ Z ∧ a ∈ field (context I u hu) hz v := by
  have H := context I u hu
  erw [exceptional_iff,criterion H.inside H.linear H.closed]
  push Not
  exact ⟨fun ⟨J,j,Z,hz,v,p,hv⟩ => ⟨J,j,Z,hz,v,hv,p⟩,
    fun ⟨J,j,Z,hz,v,hv,p⟩ => ⟨J,j,Z,hz,v,p,hv⟩⟩

theorem generic_iff (a : Dyadic.Field2) : good I u hu a ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : (observed I u hu).has Z)
      (v : J → V I u hu), v ∉ Z → Transcendental (field (context I u hu) hz v) a :=
  (avoids_iff_good I u hu a).symm.trans (criterion_field (context I u hu) a)

theorem exceptional_closed {a b : Dyadic.Field2} (ha : a ∈ exceptional I u hu)
    (hb : IsAlgebraic (through (visible I u hu) a) b) : b ∈ exceptional I u hu :=
  (exceptional_iff I u hu b).mpr (dependent (context I u hu) ((exceptional_iff I u hu a).mp ha) hb)

theorem equivalent_points {a b : Dyadic.Field2}
    (hb : IsAlgebraic (through (visible I u hu) a) b)
    (ha : IsAlgebraic (through (visible I u hu) b) a) : good I u hu a ↔ good I u hu b :=
  not_iff_not.mp ⟨fun h => exceptional_closed I u hu h hb,
    fun h => exceptional_closed I u hu h ha⟩

def layer (a : Dyadic.Field2) := relative (through (visible I u hu) a)

theorem exceptional_union : exceptional I u hu =
    ⋃ a : exceptional I u hu, (layer I u hu a.val : Set Dyadic.Field2) := by
  ext b
  rw [mem_iUnion]
  exact ⟨fun h => ⟨⟨b,h⟩,mem_relative.mpr (algebraic_of_mem (through_point _ b))⟩,
    fun ⟨a,h⟩ => exceptional_closed I u hu a.property (mem_relative.mp h)⟩

theorem exceptional_fields :
    (exceptional I u hu).Countable ∧
    ∀ a ∈ exceptional I u hu, a ∈ layer I u hu a ∧
      visible I u hu ≤ layer I u hu a ∧
      relative (layer I u hu a) = layer I u hu a ∧
      (layer I u hu a : Set Dyadic.Field2) ⊆ exceptional I u hu := by
  refine ⟨bad_countable I u hu,fun a ha =>
    ⟨mem_relative.mpr (algebraic_of_mem (through_point _ _)),?_,relative_closed _,
      fun _ h => exceptional_closed I u hu ha (mem_relative.mp h)⟩⟩
  exact fun _ h => mem_relative.mpr (algebraic_of_mem (through_base _ _ h))

theorem collapse_iff : LocalAlgebraic (context I u hu) ↔
    ∀ a, good I u hu a ↔ Transcendental (visible I u hu) a := by
  rw [collapse]
  exact forall_congr' fun a => iff_congr (avoids_iff_good I u hu a) Iff.rfl

#print axioms visible_intersection
#print axioms visible_all
#print axioms exceptional_some
#print axioms generic_iff
#print axioms exceptional_closed
#print axioms equivalent_points
#print axioms exceptional_union
#print axioms exceptional_fields
#print axioms collapse_iff

end Graviterra.Gaussian
end

end ScalarLocalApplied
