module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.PowerBasis
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part12
public import TetraStereo.Gaussian.Part13
public import TetraStereo.Gaussian.Part14
public import TetraStereo.Gaussian.Part15

@[expose] public section

section ScalarRealLaw

/-!
# Graviterra — the exact law, integer rounding and prediction

Every ordinary degree receives the two adjacent triangular weights.
The infinite part is unchanged. With an avoiding reference, the reciprocal
of the prediction rate is the lower end of the support.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History
open Set Function Hat ScalarTerms ScalarTable MeasureTheory RealDegree ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

include hd cl l hx keep

theorem rounding (k : ℕ) :
    (distribution hd cl l hx keep).mass k =
      ∫ d, max (1 - |d - ((k:ℝ)+1)|) 0 ∂law D X hd cl keep :=
  (real_law hd cl keep).rounding _ (sample hd cl hx keep l) k

theorem infinity :
    (distribution hd cl l hx keep).infinity = 1 - (law D X hd cl keep).real univ :=
  (real_law hd cl keep).infinity _ (sample hd cl hx keep l)

theorem avoids_iff :
    Avoids D X ↔ law D X hd cl keep = 0 := by
  rw [avoidance_iff hd cl l hx keep,infinity hd cl l hx keep,sub_eq_self]
  let _ := (real_law hd cl keep).finite
  rw [measureReal_eq_zero_iff,Measure.measure_univ_eq_zero]

variable (hu : Admissible D U)
include hu

theorem first_mass (q : ℝ) :
    law D X hd cl keep (Iio q) = 0 ↔ q * rate D X ≤ 1 :=
  ((real_law hd cl keep).zero_iff q).symm.trans (cutoff hd cl hx keep l hu q)

theorem reciprocal (a : 0 < rate D X) (q : ℝ) :
    0 < law D X hd cl keep (Iio q) ↔ 1 / rate D X < q := by
  rw [pos_iff_ne_zero,ne_eq,first_mass hd cl l hx keep hu,not_le,div_lt_iff₀ a]

#print axioms rounding
#print axioms infinity
#print axioms avoids_iff
#print axioms first_mass
#print axioms reciprocal

end Graviterra.ScalarIteration.History
end

end ScalarRealLaw

section ScalarColumnRecurrence

/-!
# Graviterra — visible recurrences are sharp separating observations

One old relation imposes a monic recurrence of order d. Its d input
coordinates are arbitrary. An action obeying this recurrence returns
the full first coordinate. An avoiding action returns only zero.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain ScalarMatrixRules
variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {d : ℕ} (b : Fin d → Space S →+ Space S)

def equation : Set (Index d Unit → Space S) :=
  {v | (∑ i, b i (v (i.castSucc,()))) = v (Fin.last d,())}

theorem named_sum [Module ℚ (Space S)] (l : WithLinear D ℚ)
    (hb : ∀ i, D.has (ScalarTerms.graph (b i))) (s : Finset (Fin d)) :
    Form D (fun v => ∑ i ∈ s, b i (v i)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using form_zero (I := Fin d) D
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact form_add l (D.pull (fun j : Bool => if j then none else some i) (hb i)) ih

theorem equation_old [Module ℚ (Space S)] (l : WithLinear D ℚ)
    (hb : ∀ i, D.has (ScalarTerms.graph (b i))) : D.has (equation b) :=
  D.pull (fun o : Option (Fin d) => o.elim (Fin.last d,()) (fun i => (i.castSucc,())))
    (named_sum b l hb .univ)

theorem input_full : select prev '' equation b = univ := by
  apply eq_univ_of_forall
  intro v
  let f := fun i => v (i,())
  let y := ∑ i, b i (f i)
  let w : Index d Unit → Space S :=
    fun p => Fin.snoc (α := fun _ : Fin (d+1) => Space S) f y p.1
  have e (i : Fin d) : w (i.castSucc,()) = v (i,()) := by simp only [w,Fin.snoc_castSucc,f]
  refine ⟨w,?_,funext fun p => e p.1⟩
  change (∑ i, b i (w (i.castSucc,()))) = w (Fin.last d,())
  simp only [e,w,Fin.snoc_last,y,f]

theorem input_injective (v : Index d Unit → Space S) (h : v ∈ equation b)
    (he : select prev v = 0) : v = 0 := by
  funext ⟨i,j⟩
  induction i using Fin.lastCases with
  | cast k => exact congrFun he (k,j)
  | last =>
    have e (k : Fin d) : v (k.castSucc,()) = 0 := congrFun he (k,())
    have hh : (∑ k, b k (v (k.castSucc,()))) = v (Fin.last d,()) := h
    simp only [e,AddMonoidHom.map_zero,Finset.sum_const_zero] at hh
    exact hh.symm

theorem input_rank : rank (select prev '' equation b) = (d : ℝ) := by
  rw [input_full]
  have h : rank (univ : Set (Fin d × Unit → Space S)) =
      (Fintype.card (Fin d × Unit) : ℝ) := (ranks S).whole
  simpa using h

theorem equation_rank (hp : (ambient S).alg.has (equation b)) :
    rank (equation b) = (d : ℝ) :=
  (select_rank (ranks _) hp prev (input_injective b)).trans (input_rank b)

theorem zero_test (h : Avoids D U) (hp : D.has (equation b)) :
    score (ranked S) (equation b) prev next first U = 0 := by
  have e : response (equation b) prev next first U = {0} := by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      have eq : select prev w = 0 := h hp (bot_has D) prev next
        (fun v hv e => by rw [input_injective b v hv e]; exact (select next).map_zero)
        w hw.1 (funext ((res_zero _ _ _ _).mp hw.2))
      rw [input_injective b _ hw.1 eq]
      exact (select first).map_zero
    have z : (0 : Index d Unit → Space S) ∈ equation b := by
      simp [equation]
    exact singleton_subset_iff.mpr ⟨0,⟨z,(residual prev next U).map_zero⟩,(select first).map_zero⟩
  rw [score,e]
  exact (ranks S).empty

#print axioms equation_old
#print axioms input_full
#print axioms input_injective
#print axioms equation_rank
#print axioms zero_test

end Graviterra.ScalarIteration
end

end ScalarColumnRecurrence

section ScalarColumnPolynomial

/-!
# Graviterra — algebraic dependence forces failure by degree plus one

A monic polynomial gives a concrete old recurrence with no Gaussian
simplicity assumption. For that recurrence the first-coordinate
experiment at the scalar returns rank one. Its full input rank is
the polynomial degree. These are ranks of actual arithmetic labels.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable Polynomial
variable {S : Hat.System} {D : Old (Space S)} {E : Type} [Field E]
  {c : E} {B : Subfield E} {d : ℕ}

def Recurs (B : Subfield E) (c : E) (b : Fin d → B) :=
  ∑ i, (b i).val * c ^ i.val = c ^ d

theorem monic_recurrence (p : B[X]) (hm : p.Monic) (h : aeval c p = 0) :
    Recurs B c (fun i : Fin p.natDegree => - p.coeff i) := by
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_smul] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  change ∑ i : Fin p.natDegree, (↑(-p.coeff i) : E) * c ^ i.val = c ^ p.natDegree
  simp only [Subfield.coe_neg,neg_mul,Finset.sum_neg_distrib]
  simp only [Algebra.smul_def] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

theorem min_recurrence (ha : IsAlgebraic B c) :
    ∃ b : Fin (minpoly B c).natDegree → B, Recurs B c b :=
  ⟨_,monic_recurrence _ (minpoly.monic (isAlgebraic_iff_isIntegral.mp ha)) (minpoly.aeval _ _)⟩

variable (f : E →+* AddMonoid.End (Space S)) {b : Fin d → B}

def coeffMaps (f : E →+* AddMonoid.End (Space S)) (b : Fin d → B) :=
  fun i => (f (b i).val : Space S →+ Space S)

def atVector (x : Space S) : E →+ Space S where
  toFun a := f a x
  map_zero' := by rw [_root_.map_zero]; rfl
  map_add' := by intro a b; rw [map_add]; rfl

theorem eqn_column (h : Recurs B c b) (x : Unit → Space S) :
    (fun p : Index d Unit => f (c ^ p.1.val) (x p.2)) ∈ list (f c) (equation (coeffMaps f b)) := by
  constructor
  · have e := congrArg (atVector f (x ())) h
    rw [map_sum] at e
    simp only [atVector,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul] at e
    exact e
  apply (res_zero _ _ _ _).mpr
  intro p
  change f (c ^ (p.1.val+1)) (x p.2) = f c (f (c ^ p.1.val) (x p.2))
  rw [pow_succ',map_mul]
  rfl

theorem first_full (h : Recurs B c b) :
    response (equation (coeffMaps f b)) prev next first (f c) = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨_,eqn_column f h x,?_⟩
  funext j
  change f (c ^ 0) (x j) = x j
  rw [pow_zero,map_one]
  rfl

theorem unit_test (h : Recurs B c b) :
    score (ranked S) (equation (coeffMaps f b)) prev next first (f c) = 1 := by
  erw [score,first_full f h,(ranks S).whole,Fintype.card_unit,Nat.cast_one]

theorem unit_column (h : Recurs B c b)
    (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
    (hp : (ambient S).alg.has (equation (coeffMaps f b))) :
    rank (list (f c) (equation (coeffMaps f b))) = 1 := by
  have e : rank (list (f c) (equation (coeffMaps f b))) =
      rank (response (equation (coeffMaps f b)) prev next first (f c)) := by
    apply select_rank (ranks S) (labeled hc hp)
    intro v hv he
    rw [← as_column hv,he]
    funext p
    change (f c)^[p.1.val] 0 = 0
    exact Function.iterate_fixed (f c).map_zero _
  exact e.trans (unit_test f h)

#print axioms monic_recurrence
#print axioms min_recurrence
#print axioms eqn_column
#print axioms first_full
#print axioms unit_test
#print axioms unit_column

end Graviterra.ScalarIteration
end

end ScalarColumnPolynomial

section ScalarColumnDegree

/-!
# Graviterra — the degree obstruction and its optimal observation

No simplicity or disintegration hypothesis is needed for the upper
bound on admissible lengths. For an algebraic scalar of degree d,
one d-use observation has error one against any avoiding reference.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain Polynomial
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)} {U : Space S →+ Space S}

theorem independent_of_transcendental (h : Transcendental B c) (n : ℕ) :
    LinearIndependent B (fun i : Fin n => c ^ i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let p : B[X] := ∑ j, g j • X ^ j.val
  have h0 : aeval c p = 0 := by simpa only [p,map_sum,map_smul,map_pow,aeval_X] using hg
  have he : p = 0 := transcendental_iff_injective.mp h (h0.trans (_root_.map_zero _).symm)
  have e := congrArg (fun q : B[X] => q.coeff i.val) he
  simpa [p,coeff_X_pow,Fin.val_inj] using e

theorem independent_of_lt (lt : n < (minpoly B c).natDegree) :
    LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) :=
  (linearIndependent_pow c).comp (Fin.castLE lt) (Fin.castLE_injective lt)

variable (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))

include l named in
theorem separating (ha : IsAlgebraic B c) (h : Avoids D U) :
    ∃ P : Set (Index (minpoly B c).natDegree Unit → Space S), D.has P ∧
      rank (select prev '' P) = ((minpoly B c).natDegree : ℝ) ∧
      score (ranked S) P prev next first (f c) = 1 ∧
      score (ranked S) P prev next first U = 0 := by
  obtain ⟨b,hb⟩ := min_recurrence ha
  have hp := equation_old (coeffMaps f b) l (fun i => named (b i))
  exact ⟨_,hp,input_rank _,unit_test f hb,zero_test _ h hp⟩

include hd l named hc
theorem fails_by_degree (ha : IsAlgebraic B c) :
    ¬ Density D (f c) (minpoly B c).natDegree := by
  obtain ⟨b,hb⟩ := min_recurrence ha
  have hp := equation_old (coeffMaps f b) l (fun i => named (b i))
  intro den
  have d := den hp
  rw [unit_column f hb hc (hd hp),equation_rank _ (hd hp),mul_one] at d
  exact (lt_add_one _).not_ge d

include keep
theorem degree_bound (ha : IsAlgebraic B c) (h : Density D (f c) n) :
    n < (minpoly B c).natDegree :=
  lt_of_not_ge (fun le => fails_by_degree hd l named hc ha (downward hd hc keep h le))

theorem independent (h : Density D (f c) n) :
    LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) := by
  by_cases a : IsAlgebraic B c
  · exact independent_of_lt (degree_bound hd l named hc keep a h)
  exact independent_of_transcendental a _

#print axioms independent_of_transcendental
#print axioms independent_of_lt
#print axioms separating
#print axioms fails_by_degree
#print axioms degree_bound
#print axioms independent

end Graviterra.ScalarIteration
end

end ScalarColumnDegree

section ColumnInvariantFree

/-!
# Graviterra — free coordinates for invariant labels

The unary dichotomy is an explicit hypothesis on a piece of the diagram.
It is used only on one-coordinate images of kernels of projections.
A maximal surjective coordinate projection is then injective as well.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable ScalarWitness
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S} {P : Set (I → V)}

def Invariant (D : Old V) (P : Set (I → V)) : Prop :=
  ∀ T : V →+ V, D.has (ScalarTerms.graph T) → ∀ v ∈ P, T ∘ v ∈ P

def Simple (D : Old V) : Prop :=
  ∀ P : Set (Unit → V), D.has P → Invariant D P → P = {0} ∨ P = univ

def Center (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E) : Prop :=
  ∀ T : V →+ V, D.has (ScalarTerms.graph T) →
    (∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute T U) →
    ∃ a : B, T = f a.val

def Onto (P : Set (I → V)) (s : Finset I) : Prop :=
  ∀ y : s → V, ∃ x ∈ P, select (Subtype.val : s → I) x = y

structure Free (P : Set (I → V)) (s : Finset I) : Prop where
  onto : Onto P s
  det : ∀ x ∈ P, select (Subtype.val : s → I) x = 0 → x = 0

def Extends (P : Set (I → V)) : Prop :=
  ∀ (s : Finset I) (i : I) (x : I → V), x ∈ P → select (Subtype.val : s → I) x = 0 →
    x i ≠ 0 → ∀ v : V, ∃ y ∈ P, select (Subtype.val : s → I) y = 0 ∧ y i = v

theorem Invariant.image (h : Invariant D P) (p : J → I) :
    Invariant D (select p '' P) := by
  rintro T ht _ ⟨x,hx,rfl⟩
  exact ⟨T ∘ x,h _ ht x hx,rfl⟩

theorem Invariant.kernel (h : Invariant D P) (p : J → I) :
    Invariant D (part (select p) P) := by
  intro T ht x hx
  refine ⟨h _ ht x hx.1,funext fun j => ?_⟩
  exact (congrArg T (congrFun hx.2 j)).trans T.map_zero

theorem select_old [Fintype I] [Fintype J] (hp : D.has P) (p : J → I) :
    D.has (select p '' P) := by
  have h := D.project (I := J) (J := I) (D.cap (D.pull Sum.inr hp)
    (D.pull Sum.swap (select_has D p)))
  convert h using 1
  ext u
  change (∃ v ∈ P, select p v = u) ↔ ∃ v ∈ P, u = select p v
  simp only [eq_comm]

theorem kernel_old [Fintype I] [Fintype J] (hp : D.has P) (p : J → I) :
    D.has (part (select p) P) := by
  let s : I ⊕ J → Option I := Sum.elim some (fun _ => none)
  have h := D.cap hp (D.sub s (select_has D p))
  convert h using 1
  ext u
  change u ∈ P ∧ select p u = 0 ↔ u ∈ P ∧ 0 = select p u
  rw [eq_comm (a := select p u)]

theorem Invariant.extends_coords [Fintype I] (h : Invariant D P) (hp : D.has P)
    (hs : Simple D) : Extends P := by
  intro s i x hx hz ne v
  let p := (Subtype.val : s → I)
  let q := fun _ : Unit => i
  have d := hs _ (select_old (kernel_old hp p) q) ((h.kernel p).image q)
  rcases d with d|d
  · have mem : select q x ∈ select q '' part (select p) P := ⟨x,⟨hx,hz⟩,rfl⟩
    rw [d,mem_singleton_iff] at mem
    exact (ne (congrFun mem ())).elim
  · have mem : (fun _ : Unit => v) ∈ select q '' part (select p) P := d.symm ▸ mem_univ _
    obtain ⟨y,hy,e⟩ := mem
    exact ⟨y,hy.1,hy.2,congrFun e ()⟩

theorem free_of_extends [Fintype I] (hp : H.alg.has P) (h : Extends P) :
    ∃ s, Free P s := by
  classical
  let choices := Finset.univ.filter (Onto P)
  have nonempty : choices.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun _ => ⟨0,H.zero hp,funext fun i => (Finset.notMem_empty _ i.property).elim⟩
  obtain ⟨s,hs,maximal⟩ := Finset.exists_max_image choices Finset.card nonempty
  have sur : Onto P s := (Finset.mem_filter.mp hs).2
  refine ⟨s,sur,?_⟩
  intro x hx hz
  funext i
  by_contra ne
  have out : i ∉ s := fun hi => ne (congrFun hz ⟨i,hi⟩)
  have big : Onto P (insert i s) := by
    intro y
    obtain ⟨z,zp,ze⟩ := sur (fun j => y ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
    obtain ⟨w,wp,we,wi⟩ := h s i x hx hz ne (z i - y ⟨i,Finset.mem_insert_self ..⟩)
    refine ⟨z-w,H.diff hp zp wp,?_⟩
    funext j
    change z j.val - w j.val = y j
    rcases j with ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact (congrArg (z _ - ·) wi).trans (sub_sub_cancel _ _)
    change z j - w j = _
    have a : w j = 0 := congrFun we ⟨j,hj'⟩
    rw [a,sub_zero]
    exact congrFun ze ⟨j,hj'⟩
  have le := maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩)
  rw [Finset.card_insert_of_notMem out] at le
  exact Nat.not_succ_le_self _ le

theorem Invariant.free [Fintype I] (h : Invariant D P) (hd : InAmbient H D)
    (hp : D.has P) (hs : Simple D) : ∃ s, Free P s :=
  free_of_extends (hd hp) (h.extends_coords hp hs)

#print axioms Invariant.image
#print axioms Invariant.kernel
#print axioms select_old
#print axioms kernel_old
#print axioms Invariant.extends_coords
#print axioms free_of_extends
#print axioms Invariant.free

end Graviterra.ColumnInvariant
end

end ColumnInvariantFree

section ColumnInvariantEntry

/-!
# Graviterra — the entries of an invariant label are old central maps

Use the inverse to a free coordinate projection. Restriction to each
coordinate axis and reading out one entry are operations in the old
diagram. Uniqueness of extension forces commutation with every old map.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable ScalarWitness
open scoped Classical
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)} {s : Finset I}

structure Lift (P : Set (I → V)) (s : Finset I) where
  val : (s → V) →+ (I → V)
  mem : ∀ y, val y ∈ P
  restrict : ∀ y, select (Subtype.val : s → I) (val y) = y
  inverse : ∀ x ∈ P, val (select (Subtype.val : s → I) x) = x

theorem Free.inj [Fintype I] (h : Free P s) (hp : H.alg.has P)
    {x y : I → V} (hx : x ∈ P) (hy : y ∈ P)
    (e : select (Subtype.val : s → I) x = select (Subtype.val : s → I) y) : x = y := by
  apply sub_eq_zero.mp
  exact h.det _ (H.diff hp hx hy) (by rw [map_sub,e,sub_self])

def Free.lift [Fintype I] (h : Free P s) (hp : H.alg.has P) : Lift P s := by
  choose a mem restrict using h.onto
  have inv (x) (hx : x ∈ P) : a (select (Subtype.val : s → I) x) = x :=
    h.inj hp (mem _) hx (restrict _)
  refine ⟨⟨⟨a,?_⟩,?_⟩,mem,restrict,inv⟩
  · exact inv 0 (H.zero hp)
  intro x y
  have hh : a x + a y ∈ P := by
    simpa only [zero_sub,sub_neg_eq_add] using H.diff hp (mem x) (H.diff hp (H.zero hp) (mem y))
  exact h.inj hp (mem _) hh (by rw [map_add,restrict,restrict,restrict])

def axis (j : J) : V →+ (J → V) where
  toFun x k := if k = j then x else 0
  map_zero' := funext fun _ => ite_self _
  map_add' x y := by ext k; by_cases e : k = j <;> simp [e]

theorem axis_apply (j : J) (x : V) (k : J) :
    axis j x k = if k = j then x else 0 := rfl

theorem axis_map (T : V →+ V) (j : J) (x : V) : axis j (T x) = T ∘ axis j x := by
  ext k
  by_cases e : k = j <;> simp [axis_apply,e]

namespace Lift
variable (L : Lift P s)

def entry (i : I) (j : s) : V →+ V where
  toFun v := L.val (axis j v) i
  map_zero' := congrFun ((congrArg L.val (axis j).map_zero).trans L.val.map_zero) i
  map_add' x y := congrFun ((congrArg L.val ((axis j).map_add x y)).trans (map_add L.val _ _)) i

theorem extend {y : s → V} {x : I → V} (hx : x ∈ P)
    (e : select (Subtype.val : s → I) x = y) : L.val y = x :=
  e ▸ L.inverse _ hx

theorem commutes (inv : Invariant D P) (i : I) (j : s) (T : V →+ V)
    (ht : D.has (ScalarTerms.graph T)) : Function.Commute (L.entry i j) T := by
  intro x
  have mem := inv T ht _ (L.mem (axis j x))
  apply congrFun (L.extend mem _)
  exact (congrArg (T ∘ ·) (L.restrict _)).trans (axis_map T j x).symm

theorem named [Fintype I] (hp : D.has P) (i : I) (j : s) :
    D.has (ScalarTerms.graph (L.entry i j)) := by
  have old : D.has {u : Bool ⊕ I → V | ∀ k : s,
      u (.inr k.val) = axis j (u (.inl false)) k} := by
    refine D.all (fun k : s => {u : Bool ⊕ I → V |
      u (.inr k.val) = axis j (u (.inl false)) k}) ?_
    intro k
    simp only [axis_apply]
    by_cases h : k = j
    · simp only [ite_eq_left h]
      exact D.pull (J := Bool ⊕ I) (fun b : Bool => if b then .inl false else .inr k.val) D.diag
    simp only [ite_eq_right h]
    exact D.sub (J := Bool ⊕ I) (fun b : Bool => if b then none else some (.inr k.val)) D.diag
  let eq : Bool → Bool ⊕ I := fun b => if b then .inl true else .inr i
  have h := D.project (I := Bool) (J := I)
    (D.cap (D.pull Sum.inr hp) (D.cap old (D.pull eq D.diag)))
  convert h using 1
  ext u
  change L.val (axis j (u false)) i = u true ↔
    ∃ x ∈ P, (∀ k : s, x k.val = axis j (u false) k) ∧ x i = u true
  constructor
  · exact fun e => ⟨_,L.mem _,congrFun (L.restrict _),e⟩
  rintro ⟨x,hx,he,ht⟩
  exact (congrFun (L.extend hx (show select (Subtype.val : s → I) x = axis j (u false) from
    funext he)) i).trans ht

theorem expand (y : s → V) (i : I) :
    L.val y i = ∑ j : s, L.entry i j (y j) := by
  have e : (∑ j : s, axis j (y j)) = y := by
    ext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp only [axis_apply,ite_true]
    · intro j _ hj
      exact ite_eq_right (Ne.symm hj)
    · exact fun bad => (bad (Finset.mem_univ _)).elim
  have he := congrArg L.val e
  rw [map_sum] at he
  have r := congrFun he.symm i
  rw [Finset.sum_apply] at r
  exact r

theorem entries [Fintype I] {f : E →+* AddMonoid.End V} {B : Subfield E}
    (hp : D.has P) (inv : Invariant D P) (cen : Center D f B) :
    ∃ b : I → s → B, ∀ (y : s → V) (i : I), L.val y i = ∑ j : s, f (b i j).val (y j) := by
  choose b hb using fun i j => cen (L.entry i j) (L.named hp i j) (L.commutes inv i j)
  refine ⟨b,fun y i => (L.expand y i).trans ?_⟩
  exact Finset.sum_congr rfl fun j _ => congrArg (fun T : V →+ V => T (y j)) (hb i j)

end Lift

#print axioms Free.inj
#print axioms Free.lift
#print axioms axis_map
#print axioms Lift.entry
#print axioms Lift.commutes
#print axioms Lift.named
#print axioms Lift.expand
#print axioms Lift.entries

end Graviterra.ColumnInvariant
end

end ColumnInvariantEntry

section ColumnInvariantScalar

/-!
# Graviterra — coefficient equations and their linear symmetries

On a simple piece the old central maps supply actual coefficients
for a system of equations. Hence every endomorphism linear over that
coefficient field preserves the label. This gives a second source of
free coordinate projections, valid even outside the old diagram.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)} {s : Finset I} {f : E →+* AddMonoid.End V} {B : Subfield E}

def Rows (f : E →+* AddMonoid.End V) (P : Set (I → V)) (s : Finset I) : Prop :=
  ∃ b : I → s → E, ∀ x, x ∈ P ↔ ∀ i, x i = ∑ j : s, f (b i j) (x j.val)

def Stable (f : E →+* AddMonoid.End V) (P : Set (I → V)) : Prop :=
  ∀ T : V →+ V, (∀ a : E, Function.Commute T (f a)) → ∀ x ∈ P, T ∘ x ∈ P

theorem Invariant.describe [Fintype I] (inv : Invariant D P) (hd : InAmbient H D)
    (hs : Simple D) (cen : Center D f B) (hp : D.has P) :
    ∃ s, Free P s ∧ Rows (f.comp B.subtype) P s := by
  obtain ⟨s,fr⟩ := inv.free hd hp hs
  let L := fr.lift (hd hp)
  obtain ⟨b,hb⟩ := L.entries hp inv cen
  refine ⟨s,fr,b,fun x => ?_⟩
  let y := select (Subtype.val : s → I) x
  have rhs (i : I) : L.val y i = ∑ j : s, f.comp B.subtype (b i j) (x j.val) := hb y i
  constructor
  · exact fun hx i => (congrFun (L.inverse _ hx).symm i).trans (rhs i)
  intro h
  have eq : L.val y = x := funext fun i => (rhs i).trans (h i).symm
  exact eq ▸ L.mem y

theorem Rows.stable (h : Rows f P s) : Stable f P := by
  obtain ⟨b,hb⟩ := h
  intro T ht x hx
  apply (hb _).mpr
  intro i
  change T (x i) = _
  rw [(hb x).mp hx i,map_sum]
  exact Finset.sum_congr rfl fun j _ => ht (b i j) (x j.val)

theorem Stable.extend_field (h : Stable (f.comp B.subtype) P) : Stable f P :=
  fun T ht => h T (fun a => ht a.val)

theorem Stable.select (h : Stable f P) (p : J → I) :
    Stable f (ScalarTable.select p '' P) := by
  rintro T ht _ ⟨x,hx,rfl⟩
  exact ⟨T ∘ x,h _ ht x hx,rfl⟩

theorem Stable.extends_coords (h : Stable f P) : Extends P := by
  intro s i x hx hz ne v
  let : Module E V := Module.compHom V f
  have hbot : x i ∉ (⊥ : Submodule E V) := ne
  obtain ⟨T,_,he⟩ := (0 : (⊥ : Submodule E V) →ₗ[E] V).exists_extend_of_notMem hbot v
  refine ⟨T ∘ x,h T.toAddMonoidHom (fun a u => T.map_smul a u) _ hx,?_,he⟩
  exact funext fun j => (congrArg T (congrFun hz j)).trans T.map_zero

theorem Stable.free [Fintype I] (h : Stable f P) (hp : H.alg.has P) :
    ∃ s, Free P s :=
  free_of_extends hp h.extends_coords

#print axioms Invariant.describe
#print axioms Rows.stable
#print axioms Stable.extend_field
#print axioms Stable.select
#print axioms Stable.extends_coords
#print axioms Stable.free

end Graviterra.ColumnInvariant
end

end ColumnInvariantScalar

section ColumnInvariantInterpolation

/-!
# Graviterra — independent scalar columns generate every block

An independent list of scalars acting on a nonzero vector gives an
independent list of vectors over the coefficient field. Interpolate an
arbitrary column by a linear endomorphism over the coefficient field.
Summing columns proves fullness, without a finite-degree assumption.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable Module
variable {V I J E : Type} [AddCommGroup V] [Field E]
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {B : Subfield E}

theorem interpolate (f : E →+* AddMonoid.End V) {a : I → E} (hi : LinearIndependent B a)
    {x : V} (hx : x ≠ 0) (y : I → V) :
    ∃ T : V →+ V, (∀ b : B, Function.Commute T (f b.val)) ∧ ∀ i, T (f (a i) x) = y i := by
  let : Module B V := Module.compHom V (f.comp B.subtype)
  let L : E →ₗ[B] V := {
    toFun := fun t => f t x
    map_add' := fun s t => by rw [map_add]; rfl
    map_smul' := fun b t => by
      change f (b.val * t) x = f b.val (f t x)
      rw [map_mul]
      rfl }
  have ker : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun t ht => ?_
    by_contra ne
    have h : (f t⁻¹ * f t) x = 0 := (congrArg (f t⁻¹) ht).trans (f t⁻¹).map_zero
    rw [← map_mul,inv_mul_cancel₀ ne,map_one] at h
    exact hx h
  let b := Basis.span (hi.map' L ker)
  obtain ⟨T,e⟩ := (b.constr B y).exists_extend
  refine ⟨T.toAddMonoidHom,fun u v => T.map_smul u v,fun i => ?_⟩
  have eq : T (b i : V) = y i := (LinearMap.congr_fun e (b i)).trans (b.constr_basis B y i)
  rw [show (b i : V) = f (a i) x from congrArg Subtype.val (Basis.span_apply (hi.map' L ker) i)] at eq
  exact eq

theorem sum_mem [Fintype I] [Fintype J] {P : Set (I → V)} (hp : H.alg.has P)
    (w : J → I → V) (hw : ∀ j, w j ∈ P) : ∑ j, w j ∈ P := by
  classical
  suffices ∀ s : Finset J, (∑ j ∈ s, w j) ∈ P from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using H.zero hp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simpa only [zero_sub,sub_neg_eq_add] using H.diff hp (hw j) (H.diff hp (H.zero hp) ih)

def col (f : E →+* AddMonoid.End V) (a : I → E) (v : J → V) (p : I × J) : V :=
  f (a p.1) (v p.2)

theorem Stable.full_of_columns [Fintype I] [Fintype J] {P : Set (I × J → V)}
    (stable : Stable (f.comp B.subtype) P) (hp : H.alg.has P)
    {a : I → E} (hi : LinearIndependent B a) (all : ∀ v : J → V, col f a v ∈ P) :
    P = univ := by
  classical
  apply eq_univ_of_forall
  intro y
  cases subsingleton_or_nontrivial V with
  | inl h => exact (show (0 : I × J → V) = y from Subsingleton.elim _ _) ▸ H.zero hp
  | inr h =>
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    choose T comm interp using fun j : J => interpolate f hi hx (fun i => y (i,j))
    let w (j : J) := T j ∘ col f a (axis j x)
    have mem (j : J) : w j ∈ P := stable (T j) (comm j) _ (all _)
    have eq : (∑ j, w j) = y := by
      funext p
      rw [Finset.sum_apply,Finset.sum_eq_single p.2]
      · rw [show w p.2 p = T p.2 (f (a p.1) (axis p.2 x p.2)) from rfl,axis_apply,ite_eq_left rfl]
        exact interp p.2 p.1
      · intro j _ hj
        change T j (f (a p.1) (axis j x p.2)) = 0
        erw [axis_apply,ite_eq_right (Ne.symm hj),(f _).map_zero,(T j).map_zero]
      · exact fun bad => (bad (Finset.mem_univ _)).elim
    exact eq ▸ sum_mem hp w mem

#print axioms interpolate
#print axioms sum_mem
#print axioms Stable.full_of_columns

end Graviterra.ColumnInvariant
end

end ColumnInvariantInterpolation

section ColumnInvariantRank

/-!
# Graviterra — arithmetic rank of independent columns

Project a contact onto any nonzero block. Free coordinates for that
projection remain free simultaneously on every block of the original
label. The actual rank-nullity rule then pays for all copies. Neither
the coefficient list nor the field extension needs a distinguished
first element.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable
variable {V I J E : Type} [AddCommGroup V] [Field E]
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {B : Subfield E}

theorem Free.rank [Fintype I] {P : Set (I → V)} {s : Finset I} (fr : Free P s)
    (T : Ranks H) (hp : H.alg.has P) : S.G.d P = (Fintype.card s : ℝ) := by
  have eq : select (Subtype.val : s → I) '' P = univ := eq_univ_of_forall fr.onto
  rw [select_rank T hp _ fr.det,eq,T.whole]

def contact (f : E →+* AddMonoid.End V) (a : I → E) (P : Set (I × J → V)) :=
  P ∩ range (col (J := J) f a)

def block (e : I) (j : J) : I × J := (e,j)

def restrict (s : Finset J) (p : I × s) : I × J := (p.1,p.2.val)

variable {a : I → E} {P : Set (I × J → V)}

theorem Stable.contact (h : Stable f P) (a : I → E) :
    Stable f (ColumnInvariant.contact f a P) := by
  rintro T ht _ ⟨hp,y,rfl⟩
  exact ⟨h _ ht _ hp,T ∘ y,funext fun p => (ht _ _).symm⟩

theorem injective_at (f : E →+* AddMonoid.End V) {u : E} (hu : u ≠ 0) :
    Injective (f u) := by
  apply LeftInverse.injective (g := f u⁻¹)
  intro x
  change (f u⁻¹ * f u) x = x
  rw [← map_mul,inv_mul_cancel₀ hu,map_one]
  rfl

theorem contact_rank [Fintype I] [Fintype J] (T : Ranks H)
    (hq : H.alg.has (contact f a P)) {e : I} (he : a e ≠ 0) :
    S.G.d (contact f a P) = S.G.d (select (block e) '' contact f a P) := by
  apply select_rank T hq
  rintro _ ⟨_,y,rfl⟩ hz
  have zero (j : J) : y j = 0 :=
    injective_at f he ((congrFun hz j).trans (f (a e)).map_zero.symm)
  funext p
  exact (congrArg (f _) (zero p.2)).trans (f _).map_zero

theorem columns {e : I} (he : a e ≠ 0) {s : Finset J}
    (onto : Onto (select (block e) '' contact f a P) s) (v : s → V) :
    col f a v ∈ select (restrict s) '' P := by
  obtain ⟨_,⟨_,⟨hp,y,rfl⟩,rfl⟩,eq⟩ := onto (fun j => f (a e) (v j))
  refine ⟨_,hp,funext fun p => ?_⟩
  have hv : y p.2.val = v p.2 := injective_at f he (congrFun eq p.2)
  exact congrArg (f (a p.1)) hv

theorem Stable.bound [Fintype I] [Fintype J] (stable : Stable (f.comp B.subtype) P)
    (T : Ranks H) (hp : H.alg.has P) (hi : LinearIndependent B a)
    (hq : H.alg.has (ColumnInvariant.contact f a P)) :
    (Fintype.card I : ℝ) * S.G.d (ColumnInvariant.contact f a P) ≤ S.G.d P := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [Fintype.card_eq_zero,Nat.cast_zero,zero_mul]
    exact nonneg T hp
  | inr h =>
    obtain ⟨e⟩ := h
    have he := hi.ne_zero e
    have stable' := (stable.extend_field.contact a).select (block e)
    obtain ⟨s,fr⟩ := stable'.free (select_old hq _)
    have ht := select_has H.alg (restrict (I := I) s)
    have fill := (stable.select (restrict s)).full_of_columns (image_has ht hp) hi
      (columns he fr.onto)
    have cost := nullity T ht hp
    rw [fill,T.whole,Fintype.card_prod,Nat.cast_mul] at cost
    rw [contact_rank T hq he,fr.rank T (select_old hq _),cost]
    exact le_add_of_nonneg_right (nonneg T (part_has ht hp))

#print axioms Free.rank
#print axioms Stable.contact
#print axioms injective_at
#print axioms contact_rank
#print axioms columns
#print axioms Stable.bound

end Graviterra.ColumnInvariant
end

end ColumnInvariantRank

section ColumnInvariant

/-!
# Graviterra — the power-column estimate for invariant old relations

The two local algebra hypotheses concern only unary labels and total
graphs. They are not asserted for the whole Gaussian diagram. Neither
the metric completion nor the construction of an invariant minimizer is
needed for this step. Only the graph of the single evaluated scalar has
to be arithmetic.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {S : Hat.System} {D : Old (Space S)} {E : Type} [Field E]
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {c : E}
  {J : Type} {n : ℕ} {P : Set (Index n J → Space S)}

theorem list_eq : list (f c) P = contact f (fun i : Fin (n+1) => c ^ i.val) P := by
  ext x
  constructor
  · intro h
    refine ⟨h.1,select first x,?_⟩
    funext ⟨i,j⟩
    change f (c ^ i.val) (x (0,j)) = x (i,j)
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero,pow_zero,map_one]
      rfl
    | succ i ih =>
      rw [Fin.val_succ,pow_succ',map_mul]
      exact (congrArg (f c) ih).trans ((res_zero ..).mp h.2 (i,j)).symm
  rintro ⟨hx,y,rfl⟩
  refine ⟨hx,(res_zero ..).mpr ?_⟩
  intro p
  change f (c ^ (p.1.val+1)) (y p.2) = f c (f (c ^ p.1.val) (y p.2))
  rw [pow_succ',map_mul]
  rfl

variable [Fintype J] (hd : InAmbient (ambient S) D) (hs : Simple D) (cen : Center D f B)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))

include hd hs cen hc

theorem integral (hp : D.has P) (inv : Invariant D P) :
    (∃ m : ℕ, rank P = (m : ℝ)) ∧ (∃ k : ℕ, rank (list (f c) P) = (k : ℝ)) := by
  obtain ⟨_,fr,rows⟩ := inv.describe hd hs cen hp
  refine ⟨⟨_,fr.rank (ranks S) (hd hp)⟩,?_⟩
  have h := labeled hc (hd hp)
  rw [list_eq] at h ⊢
  obtain ⟨_,free⟩ := (rows.stable.extend_field.contact _).free h
  exact ⟨_,free.rank (ranks S) h⟩

theorem column (hi : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val))
    (hp : D.has P) (inv : Invariant D P) :
    ((n : ℝ)+1) * rank (list (f c) P) ≤ rank P := by
  obtain ⟨_,_,rows⟩ := inv.describe hd hs cen hp
  have h := labeled hc (hd hp)
  rw [list_eq] at h ⊢
  have b := rows.stable.bound (ranks S) (hd hp) hi h
  rw [Fintype.card_fin,Nat.cast_succ] at b
  exact b

#print axioms list_eq
#print axioms integral
#print axioms column

end Graviterra.ColumnInvariant
end

end ColumnInvariant

section ScalarColumnSimple

/-!
# Graviterra — exact degree and sharp observation cost in a simple diagram

The local conditions are unary simplicity and the specified centre.
No assertion of simplicity for the global Gaussian diagram is made.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)} {U : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))
  (hs : ColumnInvariant.Simple D) (cen : ColumnInvariant.Center D f B)
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))

include hd cl l hc keep hs cen

theorem of_independent (hi : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) :
    Density D (f c) n := by
  apply ColumnMinimum.density_preserves hd cl l hc keep n
  intro J _ P hp inv
  exact ColumnInvariant.column hd hs cen hc hi hp inv

theorem avoids_of_transcendental (h : Transcendental B c) : Avoids D (f c) :=
  (all_iff hd cl l hc keep).mp (fun _ => of_independent hd cl l hc keep hs cen
    (independent_of_transcendental h _))

include named
theorem density_iff_independent :
    Density D (f c) n ↔ LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) :=
  ⟨independent hd l named hc keep, of_independent hd cl l hc keep hs cen⟩

theorem degree_iff (ha : IsAlgebraic B c) :
    Density D (f c) n ↔ n < (minpoly B c).natDegree :=
  ⟨degree_bound hd l named hc keep ha,
    fun h => of_independent hd cl l hc keep hs cen (independent_of_lt h)⟩

theorem scalar_avoidance : Avoids D (f c) ↔ Transcendental B c := by
  refine ⟨?_,avoids_of_transcendental hd cl l hc keep hs cen⟩
  intro a ha
  exact fails_by_degree hd l named hc ha ((all_iff hd cl l hc keep).mpr a _)

theorem algebraic_budget (ha : IsAlgebraic B c) (hu : Admissible D U)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
    (i o : J → I) (k : K → I) (hp : D.has P) :
    ((minpoly B c).natDegree : ℝ) *
      |score (ranked S) P i o k (f c) - score (ranked S) P i o k U| ≤ rank (select i '' P) := by
  have pos : 0 < (minpoly B c).natDegree :=
    (degree_iff hd cl l hc keep hs cen named ha).mp (one hd hc)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have den : Density D (f c) n :=
    (degree_iff hd cl l hc keep hs cen named ha).mpr (by rw [hn]; exact Nat.lt_succ_self _)
  rw [hn,Nat.cast_succ]
  exact budget i o k hd l cl hu hc keep den hp

#print axioms of_independent
#print axioms avoids_of_transcendental
#print axioms density_iff_independent
#print axioms degree_iff
#print axioms scalar_avoidance
#print axioms algebraic_budget

end Graviterra.ScalarIteration
end

end ScalarColumnSimple

section ScalarColumnAtom

/-!
# Graviterra — algebraic scalars and point masses

A monic old recurrence of order d produces gain one at length d+1.
Passing length d forces all mass to occur at degree d. In a simple
diagram this holds for the minimal polynomial of any algebraic scalar.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
namespace DegreeLaw

def atom (k : ℕ) : DegreeLaw where
  mass := fun i => if i = k then 1 else 0
  infinity := 0
  finite_nonneg := fun _ => by split <;> simp
  infinity_nonneg := le_rfl
  total := by
    rw [sub_zero]
    exact hasSum_ite_eq k 1

theorem point_transform (k n : ℕ) : (atom k).transform n = max ((n:ℝ) - (k:ℝ)) 0 := by
  classical
  simp only [transform,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_range]
  split
  · next h => exact (max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h.le))).symm
  · next h => exact (max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_gt h)))).symm

theorem eq_atom {p : DegreeLaw} {d : ℕ} (h : p.transform d = 0)
    (e : 1 ≤ p.transform (d+1)) : p = atom d := by
  have a : p.mass d = p.transform (d+1) := by
    have f := step p d
    rw [h,sub_zero,cdf,Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => (no_mass p d).mp h i (Finset.mem_range.mp hi)),zero_add] at f
    exact f.symm
  have b : p.mass d ≤ 1 - p.infinity := by
    simpa only [Finset.sum_singleton,p.total.tsum_eq] using
      p.total.summable.sum_le_tsum {d} (fun i _ => p.finite_nonneg i)
  have one : p.mass d = 1 := le_antisymm (b.trans (sub_le_self _ p.infinity_nonneg)) (e.trans_eq a.symm)
  refine DegreeLaw.ext (funext fun i => ?_) (by change p.infinity = 0; linarith [p.infinity_nonneg])
  change p.mass i = if i = d then 1 else 0
  split
  · next h => exact h ▸ one
  next h =>
    have m := p.total.summable.sum_le_tsum {i,d} (fun j _ => p.finite_nonneg j)
    rw [Finset.sum_pair h,one,p.total.tsum_eq] at m
    exact le_antisymm (by linarith only [p.infinity_nonneg,m]) (p.finite_nonneg i)

end DegreeLaw

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {d : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))

include hd cl l hc keep named

theorem point_mass (ha : IsAlgebraic B c) (eq : (minpoly B c).natDegree = d+1)
    (den : Density D (f c) d) : distribution hd cl l hc keep = DegreeLaw.atom d := by
  apply DegreeLaw.eq_atom
  · erw [representation]
    exact (passing hd hc cl l).mp den
  erw [representation,← eq]
  obtain ⟨b,hb⟩ := min_recurrence ha
  have hp := equation_old (coeffMaps f b) l (fun i => named (b i))
  apply le_trans _ (le_potential hd cl l hc hp)
  erw [gain,unit_column f hb hc (hd hp),equation_rank _ (hd hp),mul_one,add_sub_cancel_left]

theorem simple_atom (hs : ColumnInvariant.Simple D) (cen : ColumnInvariant.Center D f B)
    (ha : IsAlgebraic B c) (eq : (minpoly B c).natDegree = d+1) :
    distribution hd cl l hc keep = DegreeLaw.atom d :=
  point_mass hd cl l hc keep named ha eq
    ((degree_iff hd cl l hc keep hs cen named ha).mpr (eq.symm ▸ Nat.lt_succ_self d))

#print axioms DegreeLaw.point_transform
#print axioms DegreeLaw.eq_atom
#print axioms point_mass
#print axioms simple_atom

end Graviterra.ScalarIteration
end

end ScalarColumnAtom
