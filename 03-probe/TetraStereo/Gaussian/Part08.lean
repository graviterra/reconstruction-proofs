module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part06
public import TetraStereo.Gaussian.Part07

@[expose] public section

section ShearFrozen

/-!
# Graviterra — removing depth dependence from the test on the actual quotient

A varying sequence of signed score cuts coincides exactly with a fixed test
on the limit space. Each frame has its own test. No consistency of the tests
in depth is required.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

theorem hat_eq_of_separation {S : System} {K : Type} [Fintype K] {P Q : Label S K}
    (h : separation P Q ≤ 0) : hat P = hat Q := by
  have h₁ : dim (P ⊓ Q) ≤ dim P := dim_mono inf_le_left
  have h₂ : dim (P ⊓ Q) ≤ dim Q := dim_mono inf_le_right
  unfold separation at h
  apply Set.Subset.antisymm
  · apply hat_le_of_dim
    linarith only [h₁,h₂,h]
  apply hat_le_of_dim
  rw [inf_comm]
  linarith only [h₁,h₂,h]

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

theorem frozen (p : Tests I) : ∃ a : I → Test, ∀ (B : Frames I) (J : Type) [Fintype J],
    hat (testLabel B p J u hu) = hat (weightedLabel B J u hu a) := by
  choose a ha using fun i => Test.freeze u hu (fun n => p n i)
  refine ⟨a,fun B J _ => Eq.symm (hat_eq_of_separation ?_)⟩
  apply le_of_forall_pos_le_add
  intro ε he
  let c := 2 * (Fintype.card J : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hδ : 0 < ε / (c+1) := by positivity
  have h := test_separation B (fun _ => a) p J u hu (r := ε/(c+1))
    (eventually_all.mpr fun i => ha i _ hδ)
  refine h.trans ?_
  change c * (ε/(c+1)) ≤ 0 + ε
  rw [zero_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he]

#print axioms hat_eq_of_separation
#print axioms frozen

end Graviterra.Shear
end

end ShearFrozen

section ShearParity

/-!
# Graviterra — a change of adapted basis invisible modulo two

Matching the reductions of the dual matrices suffices to compare score cuts.
The transition matrix is 1+2D, hence the coordinate discrepancy has the same
boundary-strip estimate used for the shear itself.
-/

noncomputable section
namespace Graviterra.Shear
open Matrix

abbrev Residue := Matrix Site Site (ZMod 2)

namespace Frame
variable {n m : ℕ}

def reduce (n : ℕ) : R (n+1) →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2^(n+1) by rw [pow_succ]; exact dvd_mul_left _ _) _

def parity (F : Frame (n+1)) : Residue := F.dual.map (reduce n)

lemma twice_of_zero (x : R (n+1)) (h : reduce n x = 0) :
    ∃ y : R (n+1), x = 2 * y := by
  have hd : 2 ∣ x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast (reduce n),ZMod.natCast_zmod_val]
    exact h
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [hk, Nat.cast_mul, Nat.cast_ofNat]

lemma close_of_parity (F G : Frame (n+1)) (h : F.parity = G.parity) :
    ∃ D, G.dual = close D * F.dual := by
  have hz (i j : Site) : reduce n ((G.dual - F.dual) i j) = 0 := by
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun h.symm i) j
  choose d hd using fun i j => twice_of_zero _ (hz i j)
  let M : Mat (n+1) := Matrix.of d
  have he : G.dual - F.dual = (2 : R (n+1)) • M := by
    ext i j
    exact hd i j
  refine ⟨M * F.basis,?_⟩
  unfold close
  rw [add_mul, one_mul, smul_mul_assoc, Matrix.mul_assoc, F.right, mul_one,
    ← he, add_comm F.dual, sub_add_cancel]

theorem switch (F G : Frame (n+1)) (h : F.parity = G.parity)
    (s : Score) (t : ℝ) {x y : Stage (n+1) m}
    (hx : x ∈ (Adapted.mk F s t).upper) (hy : y ∈ (Adapted.mk F s t).upper)
    (e : (Adapted.mk F s t).record x = (Adapted.mk F s t).record y) :
    x-y ∈ (Adapted.mk G s t).upper := by
  let A : Adapted (n+1) m := ⟨F,s,t⟩
  obtain ⟨D,hD⟩ := close_of_parity F G h
  intro w hw
  change s.value w < t at hw
  change run m G.dual (read (n+1) m (x-y)) w = 0
  rw [hD, ← run_mul, run_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : n+1 ≤ (changed w v).card
  · rw [tp_far _ hv, zero_mul]
  have hh := s.value_le w v (le_of_not_ge hv)
  exact mul_eq_zero_of_right _ (A.safe_input hx hy e
    (hh.trans_lt (add_lt_add_left hw _)))

end Frame

#print axioms Frame.close_of_parity
#print axioms Frame.switch

end Graviterra.Shear
end

end ShearParity

section ShearCatalogue

/-!
# Graviterra — a countable catalogue for all weighted cuts

The basis is arbitrary at every depth. Only its reduction modulo two survives,
and each sequence of reductions has a single value on the ultrafilter. The
same catalogue of rational coefficients and binary matrices therefore works
for every family of depth-dependent frames, weights and thresholds.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

/-- Pick a realization at a given depth if one exists, defaulting to the
standard frame for residue matrices that are not realized. -/
def liftFrame (n : ℕ) (r : Residue) : Frame (depth n) := by
  classical
  exact if h : ∃ F : Frame (depth n), F.parity = r then h.choose
    else ⟨1,1,one_mul _,one_mul _⟩

lemma lift_parity {n : ℕ} (F : Frame (depth n)) :
    (liftFrame n F.parity).parity = F.parity := by
  have h : ∃ G : Frame (depth n), G.parity = F.parity := ⟨F,rfl⟩
  rw [liftFrame, dite_eq_left h]
  exact h.choose_spec

abbrev Code (I : Type) := (I → Residue) × (I → Params ℚ)

theorem code_countable (I : Type) [Finite I] : Countable (Code I) := inferInstance

variable {I : Type} [Fintype I] [Nonempty I] (B C : Frames I) (p : Tests I)
  (J : Type) [Fintype J] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

def prototype (r : I → Residue) : Frames I := fun n i => liftFrame n (r i)

omit [Nonempty I] in
lemma parity_limit : ∃ r : I → Residue,
    ∀ᶠ n in (u : Filter ℕ), ∀ i, (B n i).parity = (prototype r n i).parity := by
  have hh : ∀ᶠ n in (u : Filter ℕ), ∃ r : I → Residue, ∀ i, (B n i).parity = r i :=
    Eventually.of_forall (fun n => ⟨fun i => (B n i).parity,fun _ => rfl⟩)
  obtain ⟨r,hr⟩ := Ultrafilter.eventually_exists_iff.mp hh
  refine ⟨r,hr.mono (fun n hn i => ?_)⟩
  rw [prototype, ← hn i, lift_parity]

theorem test_sub_of_parity
    (h : ∀ᶠ n in (u : Filter ℕ), ∀ i, (B n i).parity = (C n i).parity) :
    hat (testLabel B p J u hu) ⊆ hat (testLabel C p J u hu) := by
  let P := testLabel B p J u hu
  let Q := testLabel C p J u hu
  have bound : dim P - dim (P ⊓ Q) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q)))
      (reports_tiny (tested B p) J u hu) (h.mono fun n hn => ?_)
    apply size_spread_record (Alphabet I n) (P n) (Q n) (reports (tested B p) J n)
    intro x y hx hy e j i
    exact Frame.switch (B n i) (C n i) (hn i)
      (p n i).score ((p n i).threshold (depth n)) (hx j i) (hy j i)
      (congrFun (congrFun e j) i)
  exact hat_le_of_dim P Q (le_antisymm (sub_nonpos.mp bound) (dim_mono inf_le_left))

theorem test_eq_of_parity
    (h : ∀ᶠ n in (u : Filter ℕ), ∀ i, (B n i).parity = (C n i).parity) :
    hat (testLabel B p J u hu) = hat (testLabel C p J u hu) :=
  Set.Subset.antisymm (test_sub_of_parity B C p J u hu h)
    (test_sub_of_parity C B p J u hu (h.mono fun _ hn i => (hn i).symm))

def catalogue (c : Code I) := rationalLabel (prototype c.1) J u hu c.2

lemma separation_congr {S : System} {K : Type} [Fintype K] {P P' : Label S K}
    (Q : Label S K) (h : hat P = hat P') :
    separation P Q = separation P' Q := by
  have hm : hat (P ⊓ Q) = hat (P' ⊓ Q) := by rw [hat_inf, hat_inf, h]
  rw [separation, separation, dim_eq_hat h, dim_eq_hat hm]

theorem catalogue_dense {ε : ℝ} (he : 0 < ε) :
    ∃ c : Code I, separation (testLabel B p J u hu) (catalogue J u hu c) < ε := by
  obtain ⟨a,ha⟩ := frozen u hu p
  obtain ⟨r,hr⟩ := parity_limit B u
  have same := (test_eq_of_parity B (prototype r) p J u hu hr).trans (ha _ J)
  obtain ⟨b,hb⟩ := rational_dense (prototype r) J u hu a he
  exact ⟨(r,b),(separation_congr _ same).trans_lt hb⟩

#print axioms code_countable
#print axioms parity_limit
#print axioms test_eq_of_parity
#print axioms catalogue_dense

end Graviterra.Shear
end

end ShearCatalogue

section ScalarCatalogue

/-!
# Graviterra — one involution for every weighted Gaussian cut

The code index uses only binary matrices and rational coefficients.
The diagram generated by those codes and the frame selectors contains
all weighted tests, even with arbitrary dependence on depth.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarGenerated

theorem dist_hat {S : Hat.System} {K : Type} [Fintype K] (P Q : Label S K) :
    ScalarTable.dist (ranked S) (hat P) (hat Q) = separation P Q := by
  change rank (hat P) + rank (hat Q) - 2 * rank (hat P ∩ hat Q) = _
  rw [← hat_inf,rank_hat,rank_hat,rank_hat]
  rfl

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def codes (c : Code I) : Cuts I :=
  tested (prototype c.1) (fun _ => Shear.rational ∘ c.2)

def observed := diagram u hu (codes I)

variable {I} (B : Frames I) (p : Tests I)

theorem has_test : (observed I u hu).has (hat (testLabel B p Unit u hu)) := by
  apply ScalarGenerated.closed (data u hu (codes I)) ⟨_,rfl⟩
  intro ε hε
  obtain ⟨c,hc⟩ := catalogue_dense B p Unit u hu hε
  exact ⟨hat (catalogue Unit u hu c),has_cut u hu (codes I) c,
    (dist_hat _ _).trans_lt hc⟩

theorem has_tests (K : Type) [Fintype K] :
    (observed I u hu).has (hat (testLabel B p K u hu)) := by
  have e : testLabel B p K u hu = productLabel (fun _ : K => testLabel B p Unit u hu) := by
    funext n
    apply AddSubgroup.ext
    intro v
    exact ⟨fun h j _ => h j,fun h j => h j ()⟩
  rw [e,hat_product]
  exact (observed I u hu).all (fun j => {v : K → V I u hu | v j ∈ un
    (testLabel B p Unit u hu)}) (fun j => (observed I u hu).pull (fun _ => j)
      (has_test u hu B p))

variable (I)

theorem all_cuts :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      ∃ J, Witness u hu (codes I) c J ∧
        ∀ (B : Frames I) (p : Tests I) (K : Type) [Fintype K],
          (fun v => J ∘ v) '' hat (testLabel B p K u hu) = hat (testLabel B p K u hu) := by
  obtain ⟨bad,hb,h⟩ := witnesses u hu (codes I)
  refine ⟨bad,hb,?_⟩
  intro c hc
  obtain ⟨J,hJ⟩ := h c hc
  exact ⟨J,hJ,fun B p K _ => hJ.setwise (has_tests u hu B p K)⟩

#print axioms dist_hat
#print axioms has_test
#print axioms has_tests
#print axioms all_cuts

end Graviterra.Gaussian
end

end ScalarCatalogue

section ScalarMatrixRules

/-!
# Graviterra — all finite rational images, preimages and sums

The minimal signature used for the lifting argument already permits the
full rational matrix calculus in every finite arity, including empty arities.
-/

noncomputable section
namespace Graviterra.ScalarMatrixRules

open Function Set ScalarTerms ScalarWitness ScalarTable
variable {V I J : Type} [AddCommGroup V] [Module ℚ V] {D : Old V}
  [Fintype I] [Fintype J] {f g : (I → V) → V}

def Form (D : Old V) (f : (I → V) → V) : Prop :=
  D.has {u : Option I → V | f (u ∘ some) = u none}

omit [Module ℚ V] in
theorem form_zero (D : Old V) : Form D (fun _ : I → V => 0) :=
  D.sub (fun b : Bool => if b then some (none : Option I) else none) D.diag

variable (lin : WithLinear D ℚ)
include lin

theorem form_one (i : I) (a : ℚ) : Form D (fun v : I → V => a • v i) :=
  D.pull (fun b : Bool => if b then none else some i) (lin.scalar a)

theorem form_add (hf : Form D f) (hg : Form D g) :
    Form D (fun v => f v + g v) := by
  let s : Bool → (Option I → Option I ⊕ Bool) :=
    fun b => plug (Sum.inl ∘ some) (Sum.inr b)
  let p : Option Bool → Option I ⊕ Bool := plug Sum.inr (Sum.inl none)
  have h := D.project (I := Option I) (J := Bool) (D.cap (D.pull (s false) hf)
    (D.cap (D.pull (s true) hg) (D.pull p lin.sum)))
  unfold Form
  convert h using 1
  ext v
  change f (v ∘ some) + g (v ∘ some) = v none ↔ ∃ w : Bool → V,
    f (v ∘ some) = w false ∧ g (v ∘ some) = w true ∧ w false + w true = v none
  constructor
  · exact fun h => ⟨ScalarLift.pair _ _,rfl,rfl,h⟩
  rintro ⟨w,e,r,t⟩
  rwa [e,r]

theorem form_sum (a : I → ℚ) (s : Finset I) :
    Form D (fun v : I → V => ∑ i ∈ s, a i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using form_zero (I := I) D
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact form_add lin (form_one lin i _) ih

def matrix (a : J → I → ℚ) (v : I → V) : J → V := fun j => ∑ i, a j i • v i

theorem matrix_graph (a : J → I → ℚ) : D.has (plot (matrix (V := V) a)) := by
  let m (j : J) : Option I → I ⊕ J := plug Sum.inl (.inr j)
  have h := D.all (fun j : J => {v : I ⊕ J → V |
    (∑ i, a j i • v (.inl i)) = v (.inr j)}) (fun j => D.pull (m j) (form_sum lin (a j) .univ))
  convert h using 1
  ext v
  change v ∘ Sum.inr = matrix a (v ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  rfl

omit lin [Module ℚ V] in
theorem map_image {φ : (I → V) → (J → V)} (hφ : D.has (plot φ))
    {P : Set (I → V)} (hp : D.has P) : D.has (φ '' P) := by
  have h := D.project (I := J) (J := I) (D.cap (D.pull Sum.swap hφ)
    (D.pull Sum.inr hp))
  convert h using 1
  ext u
  change (∃ v ∈ P, φ v = u) ↔ ∃ v, u = φ v ∧ v ∈ P
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,rfl,hv⟩
  rintro ⟨v,he,hv⟩
  exact ⟨v,hv,he.symm⟩

omit lin [Module ℚ V] in
theorem map_preimage {φ : (I → V) → (J → V)} (hφ : D.has (plot φ))
    {Q : Set (J → V)} (hq : D.has Q) : D.has (φ ⁻¹' Q) := by
  have h := D.project (I := I) (J := J) (D.cap hφ (D.pull Sum.inr hq))
  convert h using 1
  ext v
  change φ v ∈ Q ↔ ∃ w, w = φ v ∧ w ∈ Q
  simp

theorem image (a : J → I → ℚ) {P : Set (I → V)} (hp : D.has P) :
    D.has (matrix a '' P) := map_image (matrix_graph lin a) hp

theorem preimage (a : J → I → ℚ) {Q : Set (J → V)} (hq : D.has Q) :
    D.has (matrix a ⁻¹' Q) := map_preimage (matrix_graph lin a) hq

theorem sum {P Q : Set (I → V)} (hp : D.has P) (hq : D.has Q) :
    D.has (plus P Q) := by
  let x : I → I ⊕ (I ⊕ I) := fun i => .inr (.inl i)
  let y : I → I ⊕ (I ⊕ I) := fun i => .inr (.inr i)
  let s (i : I) : Option Bool → I ⊕ (I ⊕ I) :=
    plug (fun b => if b then y i else x i) (.inl i)
  have h := D.project (I := I) (J := I ⊕ I) (D.cap (D.pull x hp) (D.cap (D.pull y hq)
    (D.all (fun i : I => {v | v (x i) + v (y i) = v (.inl i)})
      (fun i => D.pull (s i) lin.sum))))
  convert h using 1
  ext u
  change (∃ v ∈ P, ∃ w ∈ Q, v + w = u) ↔ ∃ t : I ⊕ I → V,
    t ∘ Sum.inl ∈ P ∧ t ∘ Sum.inr ∈ Q ∧ ∀ i, t (.inl i) + t (.inr i) = u i
  exact ⟨fun ⟨v,hv,w,hw,e⟩ => ⟨Sum.elim v w,hv,hw,congrFun e⟩,
    fun ⟨_,hv,hw,e⟩ => ⟨_,hv,_,hw,funext e⟩⟩

#print axioms matrix_graph
#print axioms image
#print axioms preimage
#print axioms sum

end Graviterra.ScalarMatrixRules
end

end ScalarMatrixRules

section ScalarObserved

/-!
# Graviterra — the observation diagram without frame maps

Define the bare diagram by its universal property, with all weighted tests
as generators. It is contained in the diagram used to construct the
involution. This keeps the question about the bare observations separate
from the extra commutation with frame selectors.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarMatrixRules ScalarGenerated
variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

structure Contains (D : Old (V I u hu)) : Prop where
  linear : WithLinear D ℚ
  rankClosed : ScalarGenerated.Closed (ambient (model I u hu)) D
  scores : ∀ (B : Frames I) (p : Tests I), D.has (hat (testLabel B p Unit u hu))

variable (I)

def bare : Old (V I u hu) where
  has := fun P => ∀ D, Contains u hu D → D.has P
  full := fun D _ => D.full
  cap := fun hp hq D h => D.cap (hp D h) (hq D h)
  sub := by intro R T _ _ f P hp D h; exact D.sub f (hp D h)
  drop := fun hp D h => D.drop (hp D h)
  diag := fun D _ => D.diag

theorem contains_bare : Contains u hu (bare I u hu) where
  linear := ⟨fun q D h => h.linear.scalar q,fun D h => h.linear.sum⟩
  rankClosed := by
    intro J _ P hp app D h
    apply h.rankClosed hp
    intro ε hε
    obtain ⟨Q,hq,d⟩ := app ε hε
    exact ⟨Q,hq D h,d⟩
  scores := fun B p D h => h.scores B p

theorem contains_observed : Contains u hu (observed I u hu) where
  linear := ScalarGenerated.lin (data u hu (codes I))
  rankClosed := fun {_} [_] {_} => ScalarGenerated.closed (data u hu (codes I))
  scores := has_test u hu

variable {I} {K J : Type} [Fintype K] [Fintype J]
  {P Q : Set (K → V I u hu)}

omit [Fintype K] in
theorem bare_observed (hp : (bare I u hu).has P) : (observed I u hu).has P :=
  hp _ (contains_observed I u hu)

theorem bare_sum (hp : (bare I u hu).has P) (hq : (bare I u hu).has Q) :
    (bare I u hu).has (plus P Q) := ScalarMatrixRules.sum (contains_bare I u hu).linear hp hq

theorem bare_image (a : J → K → ℚ) (hp : (bare I u hu).has P) :
    (bare I u hu).has (matrix a '' P) := ScalarMatrixRules.image (contains_bare I u hu).linear a hp

theorem bare_preimage (a : K → J → ℚ) (hp : (bare I u hu).has P) :
    (bare I u hu).has (matrix a ⁻¹' P) :=
  ScalarMatrixRules.preimage (contains_bare I u hu).linear a hp

theorem bare_closed (hp : (ambient (model I u hu)).alg.has P)
    (app : ScalarClosed.Approximated (ranked (model I u hu)) (bare I u hu) P) :
    (bare I u hu).has P := (contains_bare I u hu).rankClosed hp app

theorem bare_inside : InAmbient (ambient (model I u hu)) (bare I u hu) :=
  fun {_} [_] {_} hp => incl (data u hu (codes I)) (bare_observed u hu hp)

theorem old_graph {c : Dyadic.Field2} {j : V I u hu ≃ₗ[ℚ] V I u hu}
    (w : Witness u hu (codes I) c j) {T : V I u hu → V I u hu}
    (hT : (bare I u hu).has (ScalarTerms.graph T)) (x : V I u hu) :
    j (T x) = T (j x) := w.commutes (bare_observed u hu hT) x

theorem old_fixed {c : Dyadic.Field2} {j : V I u hu ≃ₗ[ℚ] V I u hu}
    (w : Witness u hu (codes I) c j) (hp : (bare I u hu).has P) :
    (fun v => j ∘ v) '' P = P := w.setwise (bare_observed u hu hp)

#print axioms contains_bare
#print axioms contains_observed
#print axioms bare_sum
#print axioms bare_image
#print axioms bare_preimage
#print axioms bare_closed
#print axioms bare_inside
#print axioms old_fixed

end Graviterra.Gaussian
end

end ScalarObserved

section ScalarGraph

/-!
# Graviterra — agreement with a single-valued relation

Include the point at infinity as a comparison map. Its residual is
the input itself. The entire baseline vanishes for a relation having
zero vertical kernel, even when its domain is a proper subspace.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Function Set ScalarMeets ScalarTerms Cardinal
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {A : E → V →+ V} {P : Set (Bool → V)}

def first (V : Type) [AddCommGroup V] : (Bool → V) →+ (Unit → V) :=
  select (fun _ => false)

def slope (X : V →+ V) : (Bool → V) →+ (Unit → V) :=
  residual (fun _ => false) (fun _ => true) X

def verticalZero (P : Set (Bool → V)) : Prop :=
  ∀ u ∈ P, u false = 0 → u true = 0

lemma graph_vertical {X : V → V} (hx : H.alg.has (ScalarTerms.graph X)) :
    verticalZero (ScalarTerms.graph X) := by
  have h : X 0 = 0 := H.zero hx
  intro u hu h₀
  exact (show X (u false) = u true from hu).symm.trans ((congrArg X h₀).trans h)

lemma slope_agreement (P : Set (Bool → V)) (X : V →+ V) :
    part (slope X) P = P ∩ ScalarTerms.graph X := by
  ext u
  simp only [part,slope,res_zero,mem_inter_iff,ScalarTerms.graph,mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨fun h => (h ()).symm,fun h _ => h.symm⟩

lemma part_first (hp : H.alg.has P) (v : verticalZero P) :
    part (first V) P = {0} := by
  ext u
  constructor
  · intro hu
    have h₀ : u false = 0 := congrFun hu.2 ()
    exact funext fun b => by cases b; exact h₀; exact v u hu.1 h₀
  intro h
  rw [mem_singleton_iff] at h
  subst u
  exact ⟨H.zero hp,rfl⟩

def extended (A : E → V →+ V) : Option E → (Bool → V) →+ (Unit → V) :=
  fun a => a.elim (first V) (slope ∘ A)

variable (T : Ranks H) (F : Family H A)

include T F in
theorem extended_residual (hp : H.alg.has P) (st : Stable A P) (v : verticalZero P) :
    Residual H P (extended A) (first V) := by
  have r : Residual H P (slope ∘ A) (first V) :=
    separated T F (fun _ => false) (fun _ => true) hp st
  refine ⟨hp,?_,r.head,?_⟩
  · rintro (_|a)
    · exact r.head
    exact r.eqns a
  rintro (_|a) (_|b) h
  · exact (h rfl).elim
  · change slope (A b) '' part (first V) P = first V '' part (first V) P
    rw [part_first hp v,zero_map,zero_map]
  · rfl
  exact r.cross a b (fun e => h (congrArg some e))
include T F in
theorem sum_agreement (hp : H.alg.has P) (st : Stable A P) (v : verticalZero P)
    (s : Finset E) : (∑ a ∈ s, S.G.d (P ∩ ScalarTerms.graph (A a))) ≤ 1 := by
  classical
  have h := charge_sum T (extended_residual T F hp st v) (s.image some) none
  rw [Finset.sum_image (Option.some_injective E).injOn] at h
  change (∑ a ∈ s, (S.G.d (part (slope (A a)) P) - S.G.d (part (first V) P))) ≤
    (Fintype.card Unit : ℝ) at h
  simpa only [slope_agreement,part_first hp v,T.empty,sub_zero,Fintype.card_unit,
    Nat.cast_one] using h

include T in
theorem move_agreement {L : V ≃+ V} (hl : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (hs : ∀ u ∈ P, L ∘ u ∈ P)
    {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (e : ∀ x, L (X x) = Y (L x)) :
    S.G.d (P ∩ ScalarTerms.graph Y) = S.G.d (P ∩ ScalarTerms.graph X) := by
  have he : act L.toAddMonoidHom Bool '' (P ∩ ScalarTerms.graph X) =
      P ∩ ScalarTerms.graph Y := by
    apply Subset.antisymm
    · rintro _ ⟨u,⟨hu,he⟩,rfl⟩
      exact ⟨hs u hu,(e _).symm.trans (congrArg L he)⟩
    rintro w ⟨hw,hg⟩
    obtain ⟨u,hu,rfl⟩ := (stabilized T hl hp hs).symm.subset hw
    exact ⟨_,⟨hu,L.injective ((e _).trans hg)⟩,rfl⟩
  rw [← he]
  exact rank_act T hl (H.alg.cap hp hx)

include T F in
theorem no_agreement (hp : H.alg.has P) (st : Stable A P) (v : verticalZero P)
    (f : ℕ → E) (hf : Injective f) (a : E)
    (same : ∀ i, S.G.d (P ∩ ScalarTerms.graph (A (f i))) = S.G.d (P ∩ ScalarTerms.graph (A a))) :
    P ∩ ScalarTerms.graph (A a) = {0} := by
  classical
  by_contra ne
  have hh := T.strict (bot_has H.alg) (H.alg.cap hp (F.has a))
    (singleton_subset_iff.mpr ⟨H.zero hp,H.zero (F.has a)⟩) (Ne.symm ne)
  rw [T.empty] at hh
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / S.G.d (P ∩ ScalarTerms.graph (A a)))
  have bound := sum_agreement T F hp st v ((Finset.range n).image f)
  rw [Finset.sum_image hf.injOn] at bound
  simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
  exact (not_lt_of_ge bound) ((div_lt_iff₀ hh).mp hn)

#print axioms extended_residual
#print axioms sum_agreement
#print axioms move_agreement
#print axioms no_agreement

end Graviterra.ScalarTable
end

end ScalarGraph

section ScalarFullRank

/-!
# Graviterra — full normalized distance and the resolvent

From trivial intersection with a total graph we recover rank one of
the image of the difference, bijectivity, and graph distance two.
No choice of an ambient matrix representative is required.
-/

noncomputable section
namespace Graviterra.ScalarTable
open Function Set ScalarMeets ScalarTerms
variable {V : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {X : V →+ V} {Y : V → V} (T : Ranks H)

lemma graph_sub (h : H.alg.has (ScalarTerms.graph Y)) (x y : V) :
    Y (x - y) = Y x - Y y :=
  H.diff h (x := ScalarLift.pair x (Y x)) (y := ScalarLift.pair y (Y y)) rfl rfl

include T in
theorem graph_rank (h : H.alg.has (ScalarTerms.graph Y)) :
    S.G.d (ScalarTerms.graph Y) = 1 := by
  have he : first V '' ScalarTerms.graph Y = univ := by
    apply eq_univ_of_forall
    intro u
    exact ⟨ScalarLift.pair (u ()) (Y (u ())),rfl,rfl⟩
  have hh := nullity T (select_has H.alg (fun _ : Unit => false)) h
  change S.G.d (ScalarTerms.graph Y) = S.G.d (first V '' ScalarTerms.graph Y) +
    S.G.d (part (first V) (ScalarTerms.graph Y)) at hh
  simpa only [he,part_first h (graph_vertical h),T.empty,add_zero,T.whole,
    Fintype.card_unit,Nat.cast_one] using hh

structure Gap (S : Space V κ) (Y X : V → V) : Prop where
  disjoint : ScalarTerms.graph Y ∩ ScalarTerms.graph X = {0}
  invertible : Bijective (fun x => Y x - X x)
  image : S.G.r (range (fun x => Y x - X x)) = 1
  distance : ScalarTable.dist S (ScalarTerms.graph Y) (ScalarTerms.graph X) = 2
include T in
theorem full_gap (hy : H.alg.has (ScalarTerms.graph Y)) (hx : H.alg.has (ScalarTerms.graph X))
    (e : ScalarTerms.graph Y ∩ ScalarTerms.graph X = {0}) : Gap S Y X := by
  have hg : H.alg.has (plot (slope X)) :=
    minus_has T (select_has H.alg (fun _ : Unit => true)) (map_has hx (fun _ => false))
  have ht : slope X '' ScalarTerms.graph Y = univ := by
    have h := nullity T hg hy
    rw [graph_rank T hy,slope_agreement,e,T.empty,add_zero] at h
    by_contra ne
    have hs := T.strict (image_has hg hy) H.alg.full (subset_univ _) ne
    rw [T.whole,Fintype.card_unit,Nat.cast_one] at hs
    exact hs.ne h.symm
  have onto : Surjective (fun x => Y x - X x) := by
    intro y
    obtain ⟨u,hu,h⟩ := ht.symm.subset (mem_univ (fun _ : Unit => y))
    refine ⟨u false,?_⟩
    change Y (u false) - X (u false) = y
    rw [show Y (u false) = u true from hu]
    exact congrFun h ()
  refine ⟨e,⟨?_,onto⟩,?_,?_⟩
  · intro x y h
    have same : X (x-y) = Y (x-y) := by
      rw [map_sub,graph_sub hy]
      symm
      apply sub_eq_zero.mp
      rw [sub_sub_sub_comm,show Y x - X x = Y y - X y from h,sub_self]
    have z : ScalarLift.pair (x-y) (Y (x-y)) ∈ ScalarTerms.graph Y ∩ ScalarTerms.graph X :=
      ⟨rfl,same⟩
    rw [e,mem_singleton_iff] at z
    exact sub_eq_zero.mp (congrFun z false)
  · rw [onto.range_eq]
    have a := T.one (H.alg.full (I := Unit))
    rw [T.whole,Fintype.card_unit,Nat.cast_one] at a
    exact a.symm
  unfold ScalarTable.dist
  rw [e,T.empty,graph_rank T hy,graph_rank T hx]
  norm_num

#print axioms graph_sub
#print axioms graph_rank
#print axioms full_gap

end Graviterra.ScalarTable
end

end ScalarFullRank

section ScalarResolvent

/-!
# Graviterra — the uniform resolvent of an infinite orbit

The comparison can be a relation with zero vertical kernel. It need
only be invariant under the orbit maps and the conjugators. This covers
every total operator with an old graph, as well as every operator
central in the larger arithmetic table.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Function ScalarTerms ScalarMeets
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {P : Set (Bool → V)} {Y : V → V}

def Invariant (H : Ambient S) (D : Old V) (P : Set (Bool → V)) : Prop :=
  ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z → ∀ v ∈ P, Z ∘ v ∈ P

def Central (H : Ambient S) (Y : V → V) : Prop :=
  H.alg.has (ScalarTerms.graph Y) ∧
    ∀ Z : V → V, H.alg.has (ScalarTerms.graph Z) → ∀ x, Y (Z x) = Z (Y x)

variable (M : Setup H D C q U)
include M

theorem Setup.disjoint (hp : H.alg.has P) (v : verticalZero P)
    (st : Invariant H D P) : P ∩ ScalarTerms.graph (U 0) = {0} := by
  have h : Stable (mix C q U) P := by
    rintro (i|i)
    · exact st _ (M.ordinary.has (q i)) (M.keepC (q i))
    exact st _ (M.joint.has (.inr i)) (M.keepU i)
  apply no_agreement M.ranks M.joint hp h v Sum.inr Sum.inr_injective (.inr 0)
  intro i
  obtain ⟨L,hl,fixed,hu,_⟩ := M.orbit i
  exact move_agreement M.ranks hl hp (st L.toAddMonoidHom hl fixed)
    (M.joint.has (.inr 0)) hu

theorem Setup.old_disjoint (hp : D.has P) (v : verticalZero P) :
    P ∩ ScalarTerms.graph (U 0) = {0} :=
  M.disjoint (M.old hp) v (fun _ _ h => h hp)

theorem Setup.old_gap (h : D.has (ScalarTerms.graph Y)) :
    Gap S Y (U 0) :=
  full_gap M.ranks (M.old h) (M.joint.has (.inr 0))
    (M.old_disjoint h (graph_vertical (M.old h)))

theorem Setup.central_gap (h : Central H Y) : Gap S Y (U 0) := by
  apply full_gap M.ranks h.1 (M.joint.has (.inr 0))
  apply M.disjoint h.1 (graph_vertical h.1)
  intro Z hz _ v hv
  exact (h.2 _ hz _).trans (congrArg Z hv)

theorem Setup.scalar_gap (c : E) : Gap S (C c) (U 0) := by
  apply full_gap M.ranks (M.ordinary.has c) (M.joint.has (.inr 0))
  have st : Stable (mix C q U) (ScalarTerms.graph (C c)) := by
    rintro (i|i) v hv
    · exact (M.ordinary.commute c (q i) _).trans (congrArg (C (q i)) hv)
    exact (M.commute c i _).trans (congrArg (U i) hv)
  apply no_agreement M.ranks M.joint (M.ordinary.has c) st (graph_vertical (M.ordinary.has c))
    Sum.inr Sum.inr_injective (.inr 0)
  intro i
  obtain ⟨L,hl,_,hu,hc⟩ := M.orbit i
  exact move_agreement M.ranks hl (M.ordinary.has c)
    (fun _ h => (hc c _).symm.trans (congrArg L h)) (M.joint.has (.inr 0)) hu

#print axioms Setup.disjoint
#print axioms Setup.old_gap
#print axioms Setup.central_gap
#print axioms Setup.scalar_gap

end Graviterra.ScalarTable
end

end ScalarResolvent

section ScalarMaximal

/-!
# Graviterra — maximal separation on the Gaussian function model

Every old total graph, and every central arithmetic operator, differs
from the shear by a bijection. The statement for the ordinary field
allows any 2-adic fraction. It has no exceptional set.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarGenerated
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem experiment :
    Setup (ambient (model I u hu)) (observed I u hu) (fun c => action I u hu c) Cubic.q
      (Cubic.orbit (shear I u hu)) :=
  Cubic.setup (dyadic I u hu) _ _ (incl (data u hu (codes I))) (regular I u hu)
    (cuber_bijective I u hu) (cuber_shear I u hu)
    (keep_shear u hu (codes I)) (keep_cuber u hu (codes I))

variable {I} {P : Set (Bool → V I u hu)} {Y : V I u hu → V I u hu}

theorem old_relation (h : (observed I u hu).has P) (v : verticalZero P) :
    P ∩ ScalarTerms.graph (shear I u hu) = {0} := by
  simpa only [Cubic.orbit,pow_zero,pow_one] using! (experiment I u hu).old_disjoint h v

theorem observed_gap (h : (observed I u hu).has (ScalarTerms.graph Y)) :
    Gap (ranked (model I u hu)) Y (shear I u hu) := by
  simpa only [Cubic.orbit,pow_zero,pow_one] using! (experiment I u hu).old_gap h

theorem old_gap (h : (bare I u hu).has (ScalarTerms.graph Y)) :
    Gap (ranked (model I u hu)) Y (shear I u hu) :=
  observed_gap u hu (bare_observed u hu h)

omit [Module ℚ (V I u hu)] in
theorem central_gap (h : Central (ambient (model I u hu)) Y) :
    Gap (ranked (model I u hu)) Y (shear I u hu) := by
  let _ := scalars I u hu
  simpa only [Cubic.orbit,pow_zero,pow_one] using! (experiment I u hu).central_gap h
variable (I)

omit [Module ℚ (V I u hu)] in
theorem ordinary_gap (c : Dyadic.Field2) :
    Gap (ranked (model I u hu)) (action I u hu c) (shear I u hu) :=
  central_gap u hu ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

theorem no_graph : ¬ (observed I u hu).has (ScalarTerms.graph (shear I u hu)) := by
  intro h
  have hd := (observed_gap u hu h).distance
  rw [ScalarTable.dist_self] at hd
  norm_num at hd

variable {I}

theorem no_partner_graph {c : Dyadic.Field2} {J : V I u hu ≃ₗ[ℚ] V I u hu}
    (w : Witness u hu (codes I) c J) :
    ¬ (observed I u hu).has (ScalarTerms.graph (action I u hu c)) := by
  intro h
  have he : (fun x => action I u hu c x) = shear I u hu := by
    funext x
    exact J.injective ((w.commutes h x).trans (w.forward x).symm)
  exact no_graph I u hu (he ▸ h)

#print axioms experiment
#print axioms old_relation
#print axioms old_gap
#print axioms central_gap
#print axioms ordinary_gap
#print axioms no_graph
#print axioms no_partner_graph

end Graviterra.Gaussian
end

end ScalarMaximal

section ScalarRealization

/-!
# Graviterra — two presentations on the same vectors and the same ranks

A coordinate identification g interprets a predicate by its image under g.
At the identity, the shear is not central in the arithmetic table. In the
second identification, that very operator is ordinary scalar multiplication
and central. Conversely the former ordinary scalar loses centrality.
The old predicates and their ranks are identical in both presentations.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable

section
variable {S : Hat.System} [Module ℚ (Space S)] (g : Space S ≃ₗ[ℚ] Space S)

def renamed {K : Type} (P : Set (K → Space S)) := (fun v => g ∘ v) '' P

def presented {K : Type} (P : Set (K → Space S)) : Prop :=
  (ambient S).alg.has (renamed g P)

def rankAt {K : Type} (P : Set (K → Space S)) : ℝ := rank (renamed g P)

def centerAt (X : Space S → Space S) : Prop :=
  presented g (ScalarTerms.graph X) ∧ ∀ T : Space S → Space S,
    presented g (ScalarTerms.graph T) → ∀ x, X (T x) = T (X x)

def inCoordinates (T : Space S → Space S) := g ∘ T ∘ g.symm

theorem renamed_graph {X Y : Space S → Space S} (e : ∀ x, g (X x) = Y (g x)) :
    renamed g (ScalarTerms.graph X) = ScalarTerms.graph Y := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,h,rfl⟩
    exact (e _).symm.trans (congrArg g h)
  intro w h
  refine ⟨g.symm ∘ w,?_,funext fun _ => g.apply_symm_apply _⟩
  apply g.injective
  change g (X (g.symm (w false))) = g (g.symm (w true))
  rwa [e,g.apply_symm_apply,g.apply_symm_apply]

theorem presented_iff (T : Space S → Space S) :
    presented g (ScalarTerms.graph T) ↔
      (ambient S).alg.has (ScalarTerms.graph (inCoordinates g T)) := by
  have e (x) : g (T x) = inCoordinates g T (g x) := by simp [inCoordinates]
  rw [presented,renamed_graph g e]

theorem centerAt_iff {X Y : Space S → Space S} (e : ∀ x, g (X x) = Y (g x)) :
    centerAt g X ↔ Central (ambient S) Y := by
  have showX : presented g (ScalarTerms.graph X) ↔
      (ambient S).alg.has (ScalarTerms.graph Y) := by rw [presented,renamed_graph g e]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨showX.mp hx,?_⟩
    intro T ht x
    have eq (x) : g (inCoordinates g.symm T x) = T (g x) := by simp [inCoordinates]
    have hp : presented g (ScalarTerms.graph (inCoordinates g.symm T)) := by
      rw [presented,renamed_graph g eq]
      exact ht
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [← eq,← e,h _ hp,eq,e]
  rintro ⟨hy,h⟩
  refine ⟨showX.mpr hy,?_⟩
  intro T ht x
  have eT (v) : g (T v) = inCoordinates g T (g v) := by simp [inCoordinates]
  apply g.injective
  rw [e,eT,eT,e,h _ ((presented_iff g T).mp ht)]

end

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def scalarAt (g : V I u hu ≃ₗ[ℚ] V I u hu) (c : Dyadic.Field2) :=
  g.symm ∘ action I u hu c ∘ g

omit [Module ℚ (V I u hu)] in
theorem central_ordinary (c : Dyadic.Field2) :
    Central (ambient (model I u hu)) (action I u hu c) :=
  ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ ht => Dyadic.ordinary_central (dyadic I u hu) c ht⟩

omit [Module ℚ (V I u hu)] in
theorem noncentral_shear :
    ¬ Central (ambient (model I u hu)) (shear I u hu) := by
  obtain ⟨x,h⟩ := shear_not_central I u hu
  exact fun hc => h (hc.2 _ (has_graph _ (stageCube I u hu)) x).symm

structure Reversal (c : Dyadic.Field2) (g : V I u hu ≃ₗ[ℚ] V I u hu) : Prop where
  same : ∀ {K : Type} [Fintype K] {P : Set (K → V I u hu)}, (observed I u hu).has P →
    presented g P ∧ renamed g P = P ∧ rankAt g P = rank P
  original : Central (ambient (model I u hu)) (action I u hu c) ∧
    ¬ Central (ambient (model I u hu)) (shear I u hu)
  alternative : centerAt g (shear I u hu) ∧ ¬ centerAt g (action I u hu c)
  scalar : (fun x => shear I u hu x) = scalarAt I u hu g c

variable {I} {c : Dyadic.Field2} {g : V I u hu ≃ₗ[ℚ] V I u hu}

theorem reversal (h : Witness u hu (codes I) c g) : Reversal I u hu c g := by
  have a := central_ordinary I u hu c
  have b := noncentral_shear I u hu
  refine ⟨?_,⟨a,b⟩,⟨(centerAt_iff g h.forward).mpr a,
    fun h' => b ((centerAt_iff g h.backward).mp h')⟩,?_⟩
  · intro K _ P hp
    have e : renamed g P = P := h.setwise hp
    rw [presented,rankAt,e]
    exact ⟨ScalarGenerated.incl (data u hu (codes I)) hp,rfl,rfl⟩
  funext x
  exact (g.symm_apply_apply (shear I u hu x)).symm.trans (congrArg g.symm (h.forward x))

#print axioms centerAt_iff
#print axioms central_ordinary
#print axioms noncentral_shear
#print axioms reversal

end Graviterra.Gaussian
end

end ScalarRealization

section ScalarBinary

/-!
# Graviterra — the 168 binary frames

The indexing group is the group of linear automorphisms on the original
three binary coordinates. Its order follows from three independent
choices of columns, with no external enumeration.
-/

noncomputable section
namespace Graviterra.Gaussian.Binary

open Function
abbrev D := ZMod 2 × ZMod 2 × ZMod 2
abbrev Sym := D ≃ₗ[ZMod 2] D

def p : D := (1,0,0)
def q : D := (0,1,0)
def r : D := (0,0,1)

abbrev P := {x : D // x ≠ 0}
abbrev Q (a : P) := {x : D // x ∉ ({0,a.val} : Finset D)}
abbrev R (a : P) (b : Q a) := {x : D // x ∉ ({0,a.val,b.val,a.val+b.val} : Finset D)}
abbrev Triples := Σ a : P, Σ b : Q a, R a b

def columns (g : Sym) : Triples := by
  refine ⟨⟨g p,?_⟩,⟨g q,?_⟩,⟨g r,?_⟩⟩
  · exact (map_ne_zero_iff g g.injective).mpr (by decide)
  · simpa only [Finset.mem_insert,Finset.mem_singleton,map_eq_zero_iff g g.injective,
      g.injective.eq_iff] using (show ¬ (q = 0 ∨ q = p) by decide)
  · change g r ∉ ({0,g p,g q,g p+g q} : Finset D)
    rw [← map_add]
    simpa only [Finset.mem_insert,Finset.mem_singleton,map_eq_zero_iff g g.injective,
      g.injective.eq_iff] using (show ¬ (r = 0 ∨ r = p ∨ r = q ∨ r = p+q) by decide)

def applyColumns (s : Triples) : D →ₗ[ZMod 2] D where
  toFun x := x.1 • s.1.val + x.2.1 • s.2.1.val + x.2.2 • s.2.2.val
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,
      mul_smul,RingHom.id_apply]

theorem bit (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem cancel (x : D) : x+x = 0 := by
  rw [← two_smul (R := ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul]

theorem recover {x y : D} (h : x+y = 0) : y = x :=
  add_left_cancel (h.trans (cancel x).symm)

theorem inj (s : Triples) : Injective (applyColumns s) := by
  have ha := s.1.property
  have hb := s.2.1.property
  have hc := s.2.2.property
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb hc
  have z : ∀ v, applyColumns s v = 0 → v = 0 := by
    rintro ⟨x,y,t⟩
    rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> rcases bit t with rfl|rfl
    all_goals simp only [applyColumns,LinearMap.coe_mk,AddHom.coe_mk,
      zero_smul,one_smul,add_zero,zero_add]
    · exact fun _ => rfl
    · exact fun h => (hc.1 h).elim
    · exact fun h => (hb.1 h).elim
    · exact fun h => (hc.2.2.1 (recover h)).elim
    · exact fun h => (ha h).elim
    · exact fun h => (hc.2.1 (recover h)).elim
    · exact fun h => (hb.2 (recover h)).elim
    exact fun h => (hc.2.2.2 (recover h)).elim
  intro v w e
  exact sub_eq_zero.mp (z _ (by rw [map_sub,e,sub_self]))

def fromTriple (s : Triples) : Sym :=
  LinearEquiv.ofBijective (applyColumns s) ⟨inj s,Finite.surjective_of_injective (inj s)⟩

lemma first_col (s : Triples) : fromTriple s p = s.1.val := by
  change (1 : ZMod 2) • s.1.val + (0 : ZMod 2) • s.2.1.val + (0 : ZMod 2) • s.2.2.val = _
  simp

lemma second_col (s : Triples) : fromTriple s q = s.2.1.val := by
  change (0 : ZMod 2) • s.1.val + (1 : ZMod 2) • s.2.1.val + (0 : ZMod 2) • s.2.2.val = _
  simp

lemma third_col (s : Triples) : fromTriple s r = s.2.2.val := by
  change (0 : ZMod 2) • s.1.val + (0 : ZMod 2) • s.2.1.val + (1 : ZMod 2) • s.2.2.val = _
  simp

lemma decompose (x : D) : x.1 • p + x.2.1 • q + x.2.2 • r = x := by
  rcases x with ⟨a,b,c⟩
  simp [p,q,r,Prod.smul_mk,smul_eq_mul]

def frameCode : Sym ≃ Triples where
  toFun := columns
  invFun := fromTriple
  left_inv g := by
    apply LinearEquiv.ext
    intro x
    change x.1 • g p + x.2.1 • g q + x.2.2 • g r = g x
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add,decompose]
  right_inv s := by
    have h (t : Triples) : t.1.val = s.1.val → t.2.1.val = s.2.1.val →
        t.2.2.val = s.2.2.val → t = s := by
      rcases s with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
      rcases t with ⟨⟨a',ha'⟩,⟨b',hb'⟩,⟨c',hc'⟩⟩
      change a' = a → b' = b → c' = c → _
      rintro rfl rfl rfl
      rfl
    exact h _ (first_col s) (second_col s) (third_col s)

instance symFintype : Fintype Sym := Fintype.ofEquiv Triples frameCode.symm

theorem card_D : Fintype.card D = 8 := by
  simp [D,Fintype.card_prod,ZMod.card]

theorem cardP : Fintype.card P = 7 := by
  change Fintype.card {x : D // ¬ x = 0} = 7
  rw [Fintype.card_subtype_compl,card_D,Fintype.card_subtype_eq]

theorem cardQ (a : P) : Fintype.card (Q a) = 6 := by
  have h := a.property
  unfold Q
  rw [Fintype.card_subtype_compl,card_D,Fintype.card_coe]
  simp [Ne.symm h]

theorem cardR (a : P) (b : Q a) : Fintype.card (R a b) = 4 := by
  have ha := a.property
  have hb := b.property
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb
  have hn : a.val + b.val ≠ 0 := fun h => hb.2 (recover h)
  unfold R
  rw [Fintype.card_subtype_compl,card_D,Fintype.card_coe]
  simp [Ne.symm ha,Ne.symm hb.1,Ne.symm hb.2,Ne.symm hn,ha,hb.1]

theorem order : Fintype.card Sym = 168 := by
  rw [Fintype.card_congr frameCode]
  simp only [Triples,Fintype.card_sigma,cardR,Finset.sum_const,Finset.card_univ,
    cardQ,cardP,smul_eq_mul]

#print axioms frameCode
#print axioms order
#print axioms inj
#print axioms fromTriple

end Graviterra.Gaussian.Binary
end

end ScalarBinary
