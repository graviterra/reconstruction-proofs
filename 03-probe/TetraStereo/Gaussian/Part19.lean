module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.Linarith
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part06
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part18

@[expose] public section

section ShearDyadicConcrete

/-!
# Graviterra — dyadic regularity on every finite set of frame copies

The depth and slot functions are exactly N = n+1 and m = 2N⁴. Repeating
the same polynomial on every component leaves its normalized defect
unchanged. The coefficient reductions use this very same depth.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Filter Polynomial Hat

variable {I : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ atTop}

/-- The original shear satisfies the dyadic integer polynomial test. -/
theorem regular_shear (B : Dyadic.Alphabet (gaussian I u hu)) (hd : B.depth = depth) :
    Regular B (stageShear I u hu) := by
  intro p hp
  have h := tendsto (tendsto_add_atTop_nat 1) slots_diverge hp
  apply Tendsto.mono_left _ hu
  apply h.congr
  intro n
  change defect (aeval (U (depth n) (slots n)) (truncate (depth n) p)) =
    defect (finiteEval B (stageShear I u hu) p n)
  rw [finite_eq,hd]
  change _ = defect (aeval (repeatFrame I (U (depth n) (slots n))) (truncate (depth n) p))
  rw [repeatFrame_aeval,defect_repeatFrame]

#print axioms regular_shear

end Graviterra.Shear.DyadicLift
end

end ShearDyadicConcrete

section ShearDyadicFractions

/-!
# Graviterra — clearing all denominators of a rational function

For any integral domain D and field of fractions K, a rational function
over K can be written with numerator and denominator both in D[X].
This lets a graph in the quotient be tested by a single stage equation.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Polynomial
open scoped nonZeroDivisors

variable (D : Type) [CommRing D] [IsDomain D] {K : Type} [Field K]
  [Algebra D K] [IsFractionRing D K]

theorem clear (p : K[X]) :
    ∃ a : D, a ≠ 0 ∧ ∃ q : D[X], q.map (algebraMap D K) = C (algebraMap D K a) * p := by
  obtain ⟨a,hmem,ha⟩ := IsLocalization.integerNormalization_spec D⁰ p
  refine ⟨a,mem_nonZeroDivisors_iff_ne_zero.mp hmem,
    IsLocalization.integerNormalization D⁰ p,?_⟩
  rw [ha]
  ext i
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,Algebra.smul_def]

omit [IsDomain D] in
lemma nonzero_scaled {a : D} (ha : a ≠ 0) {p : K[X]} (hp : p ≠ 0) :
    C (algebraMap D K a) * p ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr fun h => ha
    (IsFractionRing.injective D K (h.trans (map_zero _).symm))) hp

theorem fraction (z : RatFunc K) :
    ∃ p q : D[X], q ≠ 0 ∧
      algebraMap K[X] (RatFunc K) (q.map (algebraMap D K)) * z =
      algebraMap K[X] (RatFunc K) (p.map (algebraMap D K)) := by
  obtain ⟨⟨u,v⟩,h⟩ := IsLocalization.surj K[X]⁰ z
  obtain ⟨a,ha,p,hp⟩ := clear D u
  obtain ⟨b,hb,q,hq⟩ := clear D v.val
  have hq' : q ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero] at hq
    exact nonzero_scaled D hb (mem_nonZeroDivisors_iff_ne_zero.mp v.property) hq.symm
  refine ⟨C b * p,C a * q,mul_ne_zero (C_ne_zero.mpr ha) hq',?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,hp,hq,map_mul,map_mul,
    map_mul,map_mul]
  change z * algebraMap K[X] (RatFunc K) v.val = algebraMap K[X] (RatFunc K) u at h
  rw [← h]
  ac_rfl

#print axioms clear
#print axioms fraction

end Graviterra.Shear.DyadicLift
end

end ShearDyadicFractions

section ShearDyadicField

/-!
# Graviterra — the full rational-function action over the ordinary dyadic field

Once nonzero polynomials over the inverse-limit integer ring are invertible,
clearing denominators gives the same for the field. The resulting field of
operators is represented by fractions of finite-stage polynomial maps.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Graviterra.Dyadic Polynomial Hat Function
variable {S : Hat.System} (B : Dyadic.Alphabet S) (T : Operators S) (h : Regular B T)

include h in
theorem field_bij (p : Field2[X]) (hp : p ≠ 0) :
    Bijective (fieldEval B T p) := by
  obtain ⟨a,ha,q,hq⟩ := clear Int2 p
  have hn : q ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero] at hq
    exact nonzero_scaled Int2 ha hp hq.symm
  have hi := integral_bij B T h q hn
  rw [← field_base,hq,map_mul,field_C,ordinary_base] at hi
  exact (Bijective.of_comp_iff' (bij_end (integral_unit B a ha)) _).mp hi

include h in
/-- Explicit evaluation, before passing to a rational function. -/
theorem polynomial_bij (p : Field2[X]) (hp : p ≠ 0) :
    Bijective (p.eval₂ (ordinary B) (liftEnd S T) : AddMonoid.End (Space S)) :=
  field_bij B T h p hp

def action : RatFunc Field2 →+* AddMonoid.End (Space S) :=
  (extend_scalars (RatFunc Field2) (fieldEval B T) (field_bij B T h)).choose

lemma action_polynomial (p : Field2[X]) :
    action B T h (algebraMap Field2[X] (RatFunc Field2) p) = fieldEval B T p :=
  (extend_scalars (RatFunc Field2) (fieldEval B T) (field_bij B T h)).choose_spec p

theorem action_X : action B T h RatFunc.X = liftEnd S T := by
  rw [← RatFunc.algebraMap_X, action_polynomial, field_X]

theorem action_C (a : Field2) : action B T h (RatFunc.C a) = ordinary B a := by
  rw [← RatFunc.algebraMap_C,action_polynomial,field_C]

theorem action_bij (z : RatFunc Field2) (hz : z ≠ 0) :
    Bijective (action B T h z) := bij_end (IsUnit.map (action B T h) hz.isUnit)

theorem equation (z : RatFunc Field2) :
    ∃ p q : Int2[X], q ≠ 0 ∧
      integralEval B T q * action B T h z = integralEval B T p := by
  obtain ⟨p,q,hq,he⟩ := fraction Int2 z
  refine ⟨p,q,hq,?_⟩
  have eq := congrArg (action B T h) he
  rw [map_mul, action_polynomial,action_polynomial,field_base,field_base] at eq
  exact eq

#print axioms polynomial_bij
#print axioms action_X
#print axioms action_C
#print axioms action_bij
#print axioms equation

end Graviterra.Shear.DyadicLift
end

end ShearDyadicField

section HatFunctions

/-!
# Graviterra — all rational functions act by actual arithmetic graphs

Clearing a denominator gives the graph equation of any rational function
in a regular operator. The denominator acts bijectively, so this is
exactly a graph. The argument works for the literal function quotient.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Polynomial
open scoped nonZeroDivisors

variable (S : System) (T : Operators S) (h : Regular S T)

theorem field_graph (q : RatFunc ℤ) :
    Named {u : Bool → Space S | fieldAction S T h q (u false) = u true} := by
  obtain ⟨⟨p,r⟩,he⟩ := IsLocalization.surj (nonZeroDivisors ℤ[X]) q
  change q * algebraMap ℤ[X] (RatFunc ℤ) r.val = algebraMap ℤ[X] (RatFunc ℤ) p at he
  rw [mul_comm] at he
  have hf := congrArg (fieldAction S T h) he
  rw [map_mul,fieldAction_poly,fieldAction_poly,liftEnd_aeval,liftEnd_aeval] at hf
  have hi := (liftEnd_bijective S _ (h r.val (mem_nonZeroDivisors_iff_ne_zero.mp r.property))).1
  have heq : {u : Bool → Space S | fieldAction S T h q (u false) = u true} =
      {u : Bool → Space S | liftEnd S (fun n => aeval (T n) p) (u false) =
        liftEnd S (fun n => aeval (T n) r.val) (u true)} := by
    ext u
    rw [mem_ofPred_eq,mem_ofPred_eq,← hi.eq_iff,← hf]
    rfl
  rw [heq]
  exact named_equation S _ _

lemma space_nontrivial : Nontrivial (Space S) := by
  by_contra h
  let _ := not_nontrivial_iff_subsingleton.mp h
  have ht : un (⊤ : Label S Unit) = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (show 0 ∈ un _ from hat_zero _))
    exact fun _ _ => Subsingleton.elim _ _
  rw [un_zero_iff,dim_top] at ht
  simp at ht

lemma field_injective : Injective (fieldAction S T h) := by
  let _ := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  let : Nontrivial (AddMonoid.End (Space S)) :=
    ⟨1,0,fun he => hx (DFunLike.congr_fun he x)⟩
  exact (fieldAction S T h).injective

local instance : CharZero (RatFunc ℤ) :=
  charZero_of_injective_algebraMap (RatFunc.algebraMap_injective ℤ)

/-- The same action, indexed by the conventional rational-function field ℚ(X). -/
lemma rat_x_transcendental : Transcendental ℚ (RatFunc.X : RatFunc ℤ) := by
  let _ := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℚ) (A := RatFunc ℤ)
    (Subsingleton.elim _ _)
  exact fun hx => RatFunc.transcendental_X
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ (RatFunc ℤ)).mpr hx)

def fromRationals : RatFunc ℚ →+* RatFunc ℤ :=
  IsFractionRing.lift (g := (aeval (R := ℚ) (RatFunc.X : RatFunc ℤ)).toRingHom)
    (transcendental_iff_injective.mp rat_x_transcendental)

lemma fromRationals_X : fromRationals RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, fromRationals, IsFractionRing.lift_algebraMap]
  exact aeval_X _

def functionAction : RatFunc ℚ →+* AddMonoid.End (Space S) :=
  (fieldAction S T h).comp fromRationals

theorem function_injective : Injective (functionAction S T h) :=
  (field_injective S T h).comp fromRationals.injective

theorem function_X : functionAction S T h RatFunc.X = liftEnd S T := by
  rw [functionAction,RingHom.comp_apply,fromRationals_X,fieldAction_X]

theorem function_graph (q : RatFunc ℚ) :
    Named {u : Bool → Space S | functionAction S T h q (u false) = u true} :=
  field_graph S T h (fromRationals q)

#print axioms field_graph
#print axioms field_injective
#print axioms function_injective
#print axioms function_X
#print axioms function_graph

end Graviterra.Hat

end
end HatFunctions

section HatOperatorRank

/-!
# Graviterra — exact rank and preservation tests for stage operators

The literal kernel and image of a lifted operator are hats of the
finite kernels and images. Consequently injectivity, surjectivity and
full rank are equivalent. Equality of two lifts and preservation of any
label have exact characterizations by limiting finite defects.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {I : Type} (S : System) (T : Operators S)

def eachMap (I : Type) : Maps S I I := fun n =>
  { toFun := fun x => T n ∘ x
    map_zero' := by ext; exact map_zero _
    map_add' := by intros; ext; exact map_add _ _ _ }

lemma each_ok (I : Type) : Compatible (eachMap S T I) (fun x => liftEnd S T ∘ x) :=
  fun _ => rfl

def zeroSet : Label S Unit := pull (eachMap S T Unit) ⊥
def outputSet : Label S Unit := push (eachMap S T Unit) ⊤

lemma kernel_hat : un (zeroSet S T) = {x | liftEnd S T x = 0} := by
  unfold un zeroSet
  rw [hat_pull _ (each_ok S T Unit),hat_bot]
  ext x
  simp [funext_iff]

lemma image_hat : un (outputSet S T) = range (liftEnd S T) := by
  unfold un outputSet
  rw [hat_push _ (each_ok S T Unit),hat_top]
  ext x
  constructor
  · rintro ⟨f,_,hf⟩
    exact ⟨f (),congrFun hf ()⟩
  rintro ⟨y,rfl⟩
  exact ⟨fun _ => y,mem_univ _,rfl⟩

def kernelEquiv (n) : zeroSet S T n ≃ (T n).ker where
  toFun x := ⟨x.val (),congrFun (show T n ∘ x.val = 0 from x.property) ()⟩
  invFun x := ⟨fun _ => x.val,funext fun _ => x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def imageEquiv (n) : outputSet S T n ≃ (T n).range where
  toFun x := ⟨x.val (),by
    obtain ⟨f,_,hf⟩ := x.property
    exact ⟨f (),congrFun hf ()⟩⟩
  invFun y := ⟨fun _ => y.val,by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨fun _ => x,trivial,funext fun _ => hx⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem kernel_limit :
    Tendsto (fun n => size (S.V n) (T n).ker) (along S)
      (𝓝 (weight {x | liftEnd S T x = 0})) := by
  rw [← kernel_hat,weight_un]
  exact (dim_tendsto (zeroSet S T)).congr fun n => size_congr _ (kernelEquiv S T n)

theorem image_limit :
    Tendsto (fun n => size (S.V n) (T n).range) (along S)
      (𝓝 (weight (range (liftEnd S T)))) := by
  rw [← image_hat,weight_un]
  exact (dim_tendsto (outputSet S T)).congr fun n => size_congr _ (imageEquiv S T n)

theorem operator_nullity :
    weight (range (liftEnd S T)) + weight {x | liftEnd S T x = 0} = 1 := by
  apply tendsto_nhds_unique ((image_limit S T).add (kernel_limit S T))
  exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun n =>
    (size_self (S.V n)).symm.trans (size_map _ (T n))

lemma kernel_rank_zero (h : Injective (liftEnd S T)) :
    weight {x | liftEnd S T x = 0} = 0 := by
  rw [← kernel_hat,weight_un,← un_zero_iff,kernel_hat]
  ext x
  exact ⟨fun hx => h (hx.trans (map_zero _).symm),by rintro rfl; exact map_zero _⟩

theorem liftEnd_injective_iff : Injective (liftEnd S T) ↔
    Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0) :=
  ⟨fun hi => by simpa only [kernel_rank_zero S T hi] using kernel_limit S T,
   liftEnd_injective S T⟩

theorem liftEnd_bijective_iff : Bijective (liftEnd S T) ↔
    Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0) :=
  ⟨fun hb => (liftEnd_injective_iff S T).mp hb.1,liftEnd_bijective S T⟩

theorem liftEnd_surjective_iff : Surjective (liftEnd S T) ↔ Injective (liftEnd S T) := by
  constructor
  · intro hs
    have h := operator_nullity S T
    have hu : range (liftEnd S T) = un (⊤ : Label S Unit) := by
      rw [range_eq_univ.mpr hs,un,hat_top]
      rfl
    rw [hu,weight_un,dim_top] at h
    have hz : weight {x | liftEnd S T x = 0} = 0 := by simpa using h
    exact liftEnd_injective S T (by simpa only [hz] using kernel_limit S T)
  exact fun hi => liftEnd_surjective S T ((liftEnd_injective_iff S T).mp hi)

theorem liftEnd_zero_iff : liftEnd S T = 0 ↔
    Tendsto (fun n => size (S.V n) (T n).range) (along S) (𝓝 0) := by
  have he : weight (range (liftEnd S T)) = 0 ↔ liftEnd S T = 0 := by
    rw [← image_hat,weight_un,← un_zero_iff,image_hat]
    constructor
    · intro h
      exact AddMonoidHom.ext fun x => h.subset (mem_range_self x)
    intro h
    rw [h]
    exact range_const
  exact ⟨fun h => by simpa only [he.mpr h] using image_limit S T,
    fun ht => he.mp (tendsto_nhds_unique (image_limit S T) ht)⟩

theorem liftEnd_eq_iff (U : Operators S) : liftEnd S T = liftEnd S U ↔
    Tendsto (fun n => size (S.V n) (T n - U n).range) (along S) (𝓝 0) := by
  have e : liftEnd S (T-U) = liftEnd S T - liftEnd S U := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_sub (realize S) (operate S T f) (operate S U f)
  rw [← sub_eq_zero,← e]
  exact liftEnd_zero_iff S _

theorem keep_hat_iff [Fintype I] (P : Label S I) :
    (∀ u ∈ hat P, liftEnd S T ∘ u ∈ hat P) ↔
      Tendsto (spread (push (eachMap S T I) P) P) (along S) (𝓝 0) := by
  let Q := push (eachMap S T I) P
  have he : (∀ u ∈ hat P, liftEnd S T ∘ u ∈ hat P) ↔ hat Q ⊆ hat P := by
    unfold Q
    rw [hat_push _ (each_ok S T I),image_subset_iff]
    exact ⟨fun h _ hu => h _ hu,fun h _ hu => h hu⟩
  rw [he,hat_subset]
  have hl := (dim_tendsto Q).sub (dim_tendsto (Q ⊓ P))
  exact ⟨fun h => by rw [h,sub_self] at hl; exact hl,
    fun ht => sub_eq_zero.mp (tendsto_nhds_unique hl ht)⟩

section
variable {S} {J : Type} (F : Maps S I J) (P : Label S I)

def restrictedKernel (n) : (restrict F P n).ker ≃ ↥((P ⊓ pull F ⊥) n) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [Fintype I] [Fintype J]

theorem map_nullity : dim P = dim (push F P) + dim (P ⊓ pull F ⊥) := by
  apply tendsto_nhds_unique (dim_tendsto P)
  apply ((dim_tendsto _).add (dim_tendsto _)).congr
  intro n
  have h := size_map (S.V n) (restrict F P n)
  rw [range_restrict,size_congr _ (restrictedKernel F P n)] at h
  exact h.symm

lemma push_equal_of_injective {φ} (hφ : Compatible F φ) (h₀ : φ 0 = 0)
    (hi : Injective φ) : dim (push F P) = dim P := by
  have he : hat (P ⊓ pull F ⊥) = hat (⊥ : Label S I) := by
    rw [hat_inf,hat_pull F hφ,hat_bot,hat_bot]
    ext x
    rw [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_singleton_iff]
    exact ⟨fun h => hi (h.2.trans h₀.symm),by rintro rfl; exact ⟨hat_zero _,h₀⟩⟩
  have hd := map_nullity F P
  rw [dim_eq_hat he,dim_bot,add_zero] at hd
  exact hd.symm

end

theorem keep_iff_of_injective [Fintype I] (P : Label S I) (hi : Injective (liftEnd S T))
    (h : ∀ u ∈ hat P, liftEnd S T ∘ u ∈ hat P) (v : I → Space S) :
    liftEnd S T ∘ v ∈ hat P ↔ v ∈ hat P := by
  let Q := push (eachMap S T I) P
  have hQ : hat Q = (fun x => liftEnd S T ∘ x) '' hat P := hat_push _ (each_ok S T I) _
  have hle : hat Q ⊆ hat P := by
    rw [hQ]
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hin : Injective (fun x : I → Space S => liftEnd S T ∘ x) :=
    fun _ _ he => funext fun i => hi (congrFun he i)
  have hd : dim Q = dim P := push_equal_of_injective _ _ (each_ok S T I)
    (funext fun _ => map_zero _) hin
  have he : hat Q = hat P := by
    by_contra ne
    exact (dim_strict hle ne).ne hd
  refine ⟨fun hv => ?_, h _⟩
  rw [← he,hQ] at hv
  obtain ⟨x,hx,hxv⟩ := hv
  exact hin hxv ▸ hx

lemma hat_zsmul (P : Label S I) (a : ℤ) {x} (hx : x ∈ hat P) : a • x ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨a • f,fun n w => (P n).zsmul_mem (hf n w) a, map_zsmul _ _ _⟩

theorem hat_smul [Fintype I] [Module ℚ (Space S)] (P : Label S I)
    (q : ℚ) {x} (hx : x ∈ hat P) : q • x ∈ hat P := by
  let F : Operators S := fun n => ((q.den : ℤ) : AddMonoid.End (S.V n))
  have e (v : Space S) : liftEnd S F v = (q.den : ℚ) • v := by
    obtain ⟨f,rfl⟩ := onto S v
    rw [← Int.cast_natCast,Int.cast_smul_eq_zsmul]
    exact map_zsmul (realize S) (q.den : ℤ) f
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hi : Injective (liftEnd S F) := by
    intro v w h
    rw [e,e] at h
    exact smul_right_injective _ hd h
  have e' (v : I → Space S) : liftEnd S F ∘ v = (q.den : ℚ) • v :=
    funext fun i => e (v i)
  have cast (z : ℤ) (v : I → Space S) : (z : ℚ) • v = z • v := by
    ext i
    change (z : ℚ) • v i = z • v i
    exact Int.cast_smul_eq_zsmul ℚ z _
  have h (u) (hu : u ∈ hat P) : liftEnd S F ∘ u ∈ hat P := by
    rw [e',← Int.cast_natCast,cast]
    exact hat_zsmul S P _ hu
  rw [← keep_iff_of_injective S F P hi h, e', ← mul_smul,Rat.den_mul_eq_num,cast]
  exact hat_zsmul S P _ hx

def subspace [Fintype I] [Module ℚ (Space S)] (P : Label S I) :
    Submodule ℚ (I → Space S) where
  carrier := hat P
  add_mem' := hat_add P
  zero_mem' := hat_zero P
  smul_mem' := fun q _ hx => hat_smul S P q hx

#print axioms kernel_limit
#print axioms image_limit
#print axioms operator_nullity
#print axioms liftEnd_bijective_iff
#print axioms liftEnd_surjective_iff
#print axioms liftEnd_eq_iff
#print axioms keep_hat_iff
#print axioms map_nullity
#print axioms keep_iff_of_injective
#print axioms hat_smul
#print axioms subspace

end Graviterra.Hat

end
end HatOperatorRank

section ShearDyadicStable

/-!
# Graviterra — arithmetic graphs and scalar invariance for the larger field

Every nonzero rational function over the ordinary dyadic field preserves
each finite-arity hat stable under the original operator. The denominator
step uses preservation in both directions for an injective arithmetic lift.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Graviterra.Dyadic Polynomial Hat Function Set
variable {S : Hat.System} (B : Dyadic.Alphabet S) (T : Operators S) (h : Regular B T)

theorem action_injective : Injective (action B T h) := by
  let _ := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  let : Nontrivial (AddMonoid.End (Space S)) :=
    ⟨1,0,fun he => hx (DFunLike.congr_fun he x)⟩
  exact (action B T h).injective

theorem action_graph (z : RatFunc Field2) :
    Named {u : Bool → Space S | action B T h z (u false) = u true} := by
  obtain ⟨p,q,hq,e⟩ := equation B T h z
  have hi := (integral_bij B T h q hq).1
  have he : {u : Bool → Space S | action B T h z (u false) = u true} =
      {u : Bool → Space S | integralEval B T p (u false) = integralEval B T q (u true)} := by
    ext u
    rw [mem_ofPred_eq,mem_ofPred_eq,← hi.eq_iff,← e]
    rfl
  rw [he]
  exact named_equation S _ _

variable {J : Type} (P : Label S J)

lemma scalar_keep (a : Int2) (x : J → Space S) (hx : x ∈ hat P) :
    integral B a ∘ x ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨fun n w => (ev (B.depth n) a).val • f n w,
    fun n w => (P n).nsmul_mem (hf n w) _,rfl⟩

lemma polynomial_keep (keep : ∀ x ∈ hat P, liftEnd S T ∘ x ∈ hat P)
    (p : Int2[X]) : ∀ x ∈ hat P, integralEval B T p ∘ x ∈ hat P := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [integral_C]
    exact scalar_keep B P a
  | add p q hp hq =>
    rw [map_add]
    exact fun x hx => hat_add P (hp x hx) (hq x hx)
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,map_mul _ _ X,integral_X]
    exact fun x hx => ih _ (keep x hx)

variable [Fintype J]

theorem action_keep (keep : ∀ x ∈ hat P, liftEnd S T ∘ x ∈ hat P)
    (z : RatFunc Field2) (x : J → Space S) (hx : x ∈ hat P) :
    action B T h z ∘ x ∈ hat P := by
  obtain ⟨p,q,hq,e⟩ := equation B T h z
  have hi := (integral_bij B T h q hq).1
  refine (keep_iff_of_injective S (finiteEval B T q) P hi
    (polynomial_keep B T P keep q) _).mp ?_
  change (integralEval B T q * action B T h z) ∘ x ∈ hat P
  rw [e]
  exact polynomial_keep B T P keep p x hx

theorem action_fixed (keep : ∀ x ∈ hat P, liftEnd S T ∘ x ∈ hat P)
    (z : RatFunc Field2) (hz : z ≠ 0) :
    (fun x => action B T h z ∘ x) '' hat P = hat P := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact action_keep B T h P keep z x hx
  intro x hx
  refine ⟨_,action_keep B T h P keep z⁻¹ x hx,?_⟩
  funext i
  change (action B T h z * action B T h z⁻¹) (x i) = x i
  rw [← map_mul,mul_inv_cancel₀ hz,map_one]
  rfl

#print axioms action_injective
#print axioms action_graph
#print axioms polynomial_keep
#print axioms action_keep
#print axioms action_fixed

end Graviterra.Shear.DyadicLift
end

end ShearDyadicStable

section ShearDyadicGaussian

/-!
# Graviterra — the tensor shear is transcendental over the ordinary dyadic field

On the original arithmetic quotient at the original scales, the evaluation
of every nonzero polynomial over the ordinary field is a bijection. Thus
the shear and the ordinary scalars generate a faithful rational-function
field. Its elements have arithmetic graphs. Distinct functions attain full
rank distance, and all nonzero functions fix every shear-stable label.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Polynomial Hat Shear ScalarTerms ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem dyadic_regular : DyadicLift.Regular (dyadic I u hu) (stageShear I u hu) :=
  DyadicLift.regular_shear (I := I) (u := u) (hu := hu) (dyadic I u hu) rfl

theorem shear_polynomial (p : Dyadic.Field2[X]) (hp : p ≠ 0) :
    Bijective (p.eval₂ (Dyadic.ordinary (dyadic I u hu)) (shear I u hu) :
      AddMonoid.End (V I u hu)) :=
  DyadicLift.polynomial_bij _ _ (dyadic_regular I u hu) p hp

def shearFunctions : RatFunc Dyadic.Field2 →+* AddMonoid.End (V I u hu) :=
  DyadicLift.action _ _ (dyadic_regular I u hu)

theorem shearFunctions_X : shearFunctions I u hu RatFunc.X = shear I u hu :=
  DyadicLift.action_X _ _ (dyadic_regular I u hu)

theorem shearFunctions_C (a : Dyadic.Field2) :
    shearFunctions I u hu (RatFunc.C a) = action I u hu a :=
  DyadicLift.action_C _ _ (dyadic_regular I u hu) a

theorem shearFunctions_injective : Injective (shearFunctions I u hu) :=
  DyadicLift.action_injective _ _ (dyadic_regular I u hu)

theorem shearFunctions_bijective (z : RatFunc Dyadic.Field2) (hz : z ≠ 0) :
    Bijective (shearFunctions I u hu z) :=
  DyadicLift.action_bij _ _ (dyadic_regular I u hu) z hz

theorem shearFunctions_graph (z : RatFunc Dyadic.Field2) :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (shearFunctions I u hu z)) :=
  DyadicLift.action_graph _ _ (dyadic_regular I u hu) z

theorem shearFunctions_keep {J : Type} [Fintype J] (P : Set (J → V I u hu))
    (hp : (ambient (model I u hu)).alg.has P)
    (keep : ∀ x ∈ P, shear I u hu ∘ x ∈ P)
    (z : RatFunc Dyadic.Field2) : ∀ x ∈ P, shearFunctions I u hu z ∘ x ∈ P := by
  obtain ⟨Q,rfl⟩ := hp
  exact DyadicLift.action_keep _ _ (dyadic_regular I u hu) Q keep z

theorem shearFunctions_fixed {J : Type} [Fintype J] (P : Set (J → V I u hu))
    (hp : (ambient (model I u hu)).alg.has P)
    (keep : ∀ x ∈ P, shear I u hu ∘ x ∈ P)
    (z : RatFunc Dyadic.Field2) (hz : z ≠ 0) :
    (fun x => shearFunctions I u hu z ∘ x) '' P = P := by
  obtain ⟨Q,rfl⟩ := hp
  exact DyadicLift.action_fixed _ _ (dyadic_regular I u hu) Q keep z hz

private lemma commuting_values {D W : Type} [CommRing D] [AddCommGroup W]
    (f : D →+* AddMonoid.End W) (a b : D) (x : W) :
    f a (f b x) = f b (f a x) :=
  DFunLike.congr_fun ((Commute.all a b).map f).eq x

private lemma separated_values {D W : Type} [CommRing D] [AddCommGroup W]
    (f : D →+* AddMonoid.End W) (hf : ∀ d, d ≠ 0 → Bijective (f d))
    (a b : D) (ne : a ≠ b) (x : W) (e : f a x = f b x) : x = 0 := by
  apply (hf (a-b) (sub_ne_zero.mpr ne)).1
  erw [(f (a-b)).map_zero, _root_.map_sub]
  exact sub_eq_zero.mpr e

theorem shearFunctions_family :
    Family (ambient (model I u hu)) (fun z => shearFunctions I u hu z) where
  has := shearFunctions_graph I u hu
  commute := commuting_values (shearFunctions I u hu)
  sep := separated_values (shearFunctions I u hu) (shearFunctions_bijective I u hu)

theorem shearFunctions_gap {a b : RatFunc Dyadic.Field2} (ne : a ≠ b) :
    Gap (ranked (model I u hu)) (shearFunctions I u hu a) (shearFunctions I u hu b) := by
  refine full_gap (ranks _) (shearFunctions_graph I u hu a) (shearFunctions_graph I u hu b) ?_
  apply Set.Subset.antisymm
  · rintro v ⟨ha,hb⟩
    have e : shearFunctions I u hu a (v false) = v true := ha
    have h₀ := (shearFunctions_family I u hu).sep a b ne (v false) (e.trans
      (show shearFunctions I u hu b (v false) = v true from hb).symm)
    have h₁ : v true = 0 := e.symm.trans ((congrArg (shearFunctions I u hu a) h₀).trans
      (_root_.map_zero _))
    exact funext fun j => by cases j with | false => exact h₀ | true => exact h₁
  exact Set.singleton_subset_iff.mpr ⟨_root_.map_zero (shearFunctions I u hu a),
    _root_.map_zero (shearFunctions I u hu b)⟩

#print axioms dyadic_regular
#print axioms shear_polynomial
#print axioms shearFunctions_X
#print axioms shearFunctions_C
#print axioms shearFunctions_injective
#print axioms shearFunctions_bijective
#print axioms shearFunctions_graph
#print axioms shearFunctions_keep
#print axioms shearFunctions_fixed
#print axioms shearFunctions_family
#print axioms shearFunctions_gap

end Graviterra.Gaussian
end

end ShearDyadicGaussian

section ShearDyadicOrbit

/-!
# Graviterra — cubing has an infinite orbit on every nonconstant function

If a presentation has equal numerator and denominator degree, subtract
their leading coefficient ratio. The resulting nonzero numerator has
different degree from its denominator. Cross-multiplication now separates
all substitutions X ↦ X^(3^i) by ordinary degree alone, over every field.
-/

noncomputable section
namespace Graviterra.Shear.CubicFunction
open Function Polynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

def variablePower (i : ℕ) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := (ι).comp (expand K (3^i)).toRingHom)
    ((RatFunc.algebraMap_injective K).comp (expand_injective (by positivity : 0 < (3:ℕ)^i)))

theorem variablePower_poly (i : ℕ) (p : K[X]) :
    variablePower i (ι p) = ι (expand K (3^i) p) := by
  rw [variablePower,IsFractionRing.lift_algebraMap]
  rfl

theorem variablePower_C (i : ℕ) (a : K) :
    variablePower i (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C,variablePower_poly,expand_C]

theorem variablePower_X (i : ℕ) :
    variablePower i (RatFunc.X : RatFunc K) = RatFunc.X ^ (3^i) := by
  rw [← RatFunc.algebraMap_X,variablePower_poly,expand_X,map_pow]

theorem variablePower_zero (z : RatFunc K) : variablePower 0 z = z := by
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * ι q.val = ι p at e
  have hq : ι q.val ≠ 0 := fun hz =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.property
      (RatFunc.algebraMap_injective K (hz.trans (map_zero _).symm))
  apply mul_right_cancel₀ hq
  have he := congrArg (variablePower 0) e
  rw [map_mul,variablePower_poly,variablePower_poly,pow_zero,expand_one,expand_one] at he
  exact he.trans e.symm

def Nonconstant (z : RatFunc K) : Prop := ∀ a, z ≠ RatFunc.C a

theorem shifted (z : RatFunc K) (h : Nonconstant z) :
    ∃ (a : K) (p q : K[X]), p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree ≠ q.natDegree ∧
      (z - RatFunc.C a) * ι q = ι p := by
  obtain ⟨⟨p,d⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  let q := d.val
  change z * ι q = ι p at e
  have hq : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have ni : ι q ≠ 0 := fun he =>
    hq (RatFunc.algebraMap_injective K (he.trans (map_zero _).symm))
  have nonzero (a : K) : p - C a * q ≠ 0 := by
    intro ht
    apply h a
    apply mul_right_cancel₀ ni
    rw [e,sub_eq_zero.mp ht,map_mul,RatFunc.algebraMap_C]
  by_cases same : p.natDegree = q.natDegree
  · let a := p.leadingCoeff / q.leadingCoeff
    refine ⟨a,p-C a*q,q,nonzero a,hq,?_,?_⟩
    · intro he
      apply leadingCoeff_ne_zero.mpr (nonzero a)
      rw [← coeff_natDegree,he,coeff_sub,coeff_C_mul,coeff_natDegree,
        ← same,coeff_natDegree,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq),sub_self]
    rw [sub_mul,e,map_sub,map_mul,RatFunc.algebraMap_C]
  exact ⟨0,p,q,by simpa using nonzero 0,hq,same,by simpa using e⟩

theorem orbit_injective {z : RatFunc K} (h : Nonconstant z) :
    Injective (fun i => variablePower i z) := by
  obtain ⟨a,p,q,hp,hq,hd,e⟩ := shifted z h
  have hu (i : ℕ) :
      (variablePower i z - RatFunc.C a) * ι (expand K (3^i) q) = ι (expand K (3^i) p) := by
    simpa only [map_mul,map_sub,variablePower_C,variablePower_poly] using
      congrArg (variablePower i) e
  intro i j same
  have cross : expand K (3^i) p * expand K (3^j) q =
      expand K (3^j) p * expand K (3^i) q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul,map_mul,← hu,← hu,show variablePower i z = variablePower j z from same]
    exact mul_right_comm _ _ _
  have deg := congrArg natDegree cross
  rw [natDegree_mul ((expand_ne_zero (by positivity)).mpr hp)
    ((expand_ne_zero (by positivity)).mpr hq),
    natDegree_mul ((expand_ne_zero (by positivity)).mpr hp)
      ((expand_ne_zero (by positivity)).mpr hq)] at deg
  simp only [natDegree_expand] at deg
  have dc : (p.natDegree : ℤ) * 3^i + q.natDegree * 3^j =
      p.natDegree * 3^j + q.natDegree * 3^i := by exact_mod_cast deg
  have he : ((p.natDegree : ℤ) - q.natDegree) * (3^i-3^j) = 0 := by linarith only [dc]
  have ne : (p.natDegree : ℤ) - q.natDegree ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  exact (pow_right_strictMono₀ (by decide : (1:ℤ) < 3)).injective
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ne))

theorem nonconstant_orbit {z : RatFunc K} (h : Nonconstant z) (i : ℕ) :
    Nonconstant (variablePower i z) := by
  intro a he
  apply h a
  exact (variablePower i).injective (he.trans (variablePower_C i a).symm)

/-- Passing from the generators to every rational function uses cancellation
of the invertible denominator in the endomorphism ring. -/
theorem transport {A : Type} [Ring A] (ρ : RatFunc K →+* A) (i : ℕ) (L : A)
    (hc : ∀ c : K, L * ρ (RatFunc.C c) = ρ (RatFunc.C c) * L)
    (hx : L * ρ RatFunc.X = ρ RatFunc.X^(3^i) * L) (z : RatFunc K) :
    L * ρ z = ρ (variablePower i z) * L := by
  let τ := ρ.comp (variablePower i)
  let P := ρ.comp ι
  let Q := τ.comp ι
  have x : L * P X = Q X * L := by
    change L * ρ RatFunc.X = ρ (variablePower i RatFunc.X) * L
    rw [variablePower_X,map_pow,hx]
  have poly (p : K[X]) : L * P p = Q p * L := by
    induction p using Polynomial.induction_on with
    | C a =>
      change L * ρ (RatFunc.C a) = ρ (variablePower i (RatFunc.C a)) * L
      rw [variablePower_C,hc]
    | add p q hp hq => rw [map_add,map_add,mul_add,add_mul,hp,hq]
    | monomial k a ih =>
      rw [pow_succ,← mul_assoc,map_mul P _ X,map_mul Q _ X,
        ← mul_assoc,ih,mul_assoc,x,mul_assoc]
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * ι q.val = ι p at e
  have hq : ι q.val ≠ 0 := fun hz =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.property
      (RatFunc.algebraMap_injective K (hz.trans (map_zero _).symm))
  change L * ρ z = τ z * L
  apply (IsUnit.map ρ hq.isUnit).mul_right_cancel
  have y : L * ρ (ι q.val) = τ (ι q.val) * L := poly q.val
  rw [mul_assoc, ← map_mul, e, mul_assoc, y, ← mul_assoc (τ z), ← map_mul, e]
  exact poly p

#print axioms transport
#print axioms variablePower_X
#print axioms variablePower_zero
#print axioms shifted
#print axioms orbit_injective
#print axioms nonconstant_orbit

end Graviterra.Shear.CubicFunction
end

end ShearDyadicOrbit

section ShearDyadicSetup

/-!
# Graviterra — transporting the exchange hypotheses to a rational function

The cubing orbit for the generator induces a separate infinite orbit for
every nonconstant function of that generator. It uses the same ordinary
scalars, old parameters, and conjugators.
-/

noncomputable section
namespace Graviterra.Shear.CubicFunction
open Function ScalarMeets ScalarTable ScalarTerms

variable {V K : Type} [AddCommGroup V] [Field K]
  {κ : Cardinal.{0}} {S : Space V κ} {H : Ambient S} {D : Old V}
  {C : K → V →+ V} {q : ℕ → K} {U : ℕ → V →+ V}

def symbol (q : ℕ → K) (z : RatFunc K) : ℕ ⊕ ℕ → RatFunc K
  | .inl n => RatFunc.C (q n)
  | .inr i => variablePower i z

theorem symbol_inj (hq : Injective q) {z : RatFunc K} (hz : Nonconstant z) :
    Injective (symbol q z) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hq (RatFunc.C_injective h))
  · exact (nonconstant_orbit hz j (q i) h.symm).elim
  · exact (nonconstant_orbit hz i (q j) h).elim
  exact congrArg Sum.inr (orbit_injective hz h)

variable (ρ : RatFunc K →+* AddMonoid.End V)

def orbit (z : RatFunc K) (i : ℕ) : V →+ V := ρ (variablePower i z)

lemma orbit_zero (z : RatFunc K) : orbit ρ z 0 = ρ z := by
  unfold orbit
  rw [variablePower_zero]

theorem lifted (M : Setup H D C q U) (F : Family H (fun z => ρ z))
    (hc : ∀ a, ρ (RatFunc.C a) = C a)
    (hx : ∀ i, ρ RatFunc.X ^ (3^i) = U i)
    (keep : ∀ z, Preserves D (ρ z)) (z : RatFunc K) (hz : Nonconstant z) :
    Setup H D C q (orbit ρ z) := by
  have eq (a : ℕ ⊕ ℕ) : mix C q (orbit ρ z) a = ρ (symbol q z a) := by
    cases a with
    | inl i => exact (hc (q i)).symm
    | inr i => rfl
  have hf : Family H (mix C q (orbit ρ z)) := by
    rw [funext eq]
    exact ⟨fun i => F.has (symbol q z i),fun i j => F.commute (symbol q z i) (symbol q z j),
      fun i j h => F.sep (symbol q z i) (symbol q z j) ((symbol_inj M.inj hz).ne h)⟩
  refine ⟨M.ranks,M.old,M.inj,M.ordinary,hf,?_,M.keepC,
    fun i => keep (variablePower i z),?_⟩
  · intro a i
    rw [← hc]
    exact F.commute _ _
  intro i
  obtain ⟨L,hl,ho,hu,hL⟩ := M.orbit i
  refine ⟨L,hl,ho,?_,hL⟩
  let Z : AddMonoid.End V := L.toAddMonoidHom
  have comm (a : K) : Z * ρ (RatFunc.C a) = ρ (RatFunc.C a) * Z := by
    rw [hc]
    exact AddMonoidHom.ext (hL a)
  have step : Z * ρ RatFunc.X = ρ RatFunc.X ^ (3^i) * Z := by
    have e : ρ RatFunc.X = U 0 := by simpa using! hx 0
    erw [hx i,e]
    exact AddMonoidHom.ext hu
  rw [orbit_zero]
  exact fun x => DFunLike.congr_fun (transport ρ i Z comm step z) x

#print axioms symbol_inj
#print axioms lifted

end Graviterra.Shear.CubicFunction
end

end ShearDyadicSetup

section ShearDyadicExchange

/-!
# Graviterra — exchange and maximal separation for every nonconstant function

Fix a nonconstant rational function z over the entire ordinary dyadic field.
Its value at the shear differs by full rank from every observed total graph
and from every central arithmetic operator. For all but countably many
ordinary scalars it can be interchanged with that scalar by a rational linear
involution on the original quotient, keeping the observed diagram. The
countable exceptional set is allowed to depend on z.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable Cardinal
open scoped Cardinal

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {z : RatFunc Dyadic.Field2}

theorem shearFunctions_preserve (a : RatFunc Dyadic.Field2) :
    Preserves (observed I u hu) (shearFunctions I u hu a) := by
  intro K _ P hp
  exact shearFunctions_keep I u hu P ((experiment I u hu).old hp)
    (keep_shear u hu (codes I) hp) a

theorem shearFunctions_experiment (hz : CubicFunction.Nonconstant z) :
    Setup (ambient (model I u hu)) (observed I u hu) (fun c => action I u hu c) Cubic.q
      (CubicFunction.orbit (shearFunctions I u hu) z) := by
  refine CubicFunction.lifted (shearFunctions I u hu) (experiment I u hu)
    (shearFunctions_family I u hu) (shearFunctions_C I u hu) ?_
    (shearFunctions_preserve I u hu) z hz
  intro i
  rw [shearFunctions_X]
  rfl

variable {I} {Y : V I u hu → V I u hu}

theorem shearFunctions_observed_gap (hz : CubicFunction.Nonconstant z)
    (h : (observed I u hu).has (ScalarTerms.graph Y)) :
    Gap (ranked (model I u hu)) Y (shearFunctions I u hu z) := by
  have hh := (shearFunctions_experiment I u hu hz).old_gap h
  rw [CubicFunction.orbit_zero] at hh
  exact hh

omit [Module ℚ (V I u hu)] in
theorem shearFunctions_central_gap (hz : CubicFunction.Nonconstant z)
    (h : Central (ambient (model I u hu)) Y) :
    Gap (ranked (model I u hu)) Y (shearFunctions I u hu z) := by
  let _ := scalars I u hu
  have hh := (shearFunctions_experiment I u hu hz).central_gap h
  rw [CubicFunction.orbit_zero] at hh
  exact hh

variable (I)

omit [Module ℚ (V I u hu)] in
theorem shearFunctions_central_iff :
    Central (ambient (model I u hu)) (shearFunctions I u hu z) ↔
      ∃ c, z = RatFunc.C c := by
  constructor
  · intro h
    by_contra ne
    have hz : CubicFunction.Nonconstant z := fun c e => ne ⟨c,e⟩
    have e := (shearFunctions_central_gap u hu hz h).distance
    rw [ScalarTable.dist_self] at e
    norm_num at e
  rintro ⟨c,rfl⟩
  rw [shearFunctions_C]
  exact ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

theorem shearFunctions_exchange (hz : CubicFunction.Nonconstant z) :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ J,
      Interchange (observed I u hu) (shearFunctions I u hu z) (action I u hu c) J := by
  have M := shearFunctions_experiment I u hu hz
  obtain ⟨bad,hb,result⟩ := direct M ℚ (ScalarGenerated.dense (data u hu (codes I)))
    (ScalarGenerated.lin (data u hu (codes I))) aleph0_lt_continuum (space_sum (model I u hu))
  refine ⟨bad,hb,?_⟩
  intro c hc
  have sw := (result c hc).2
  rw [CubicFunction.orbit_zero] at sw
  exact actual M.old (shearFunctions_graph I u hu z) (Dyadic.arithmetic (dyadic I u hu) c) sw

#print axioms shearFunctions_preserve
#print axioms shearFunctions_experiment
#print axioms shearFunctions_observed_gap
#print axioms shearFunctions_central_gap
#print axioms shearFunctions_central_iff
#print axioms shearFunctions_exchange

end Graviterra.Gaussian
end

end ShearDyadicExchange

section ShearDyadicHomogeneity

/-!
# Graviterra — one orbit contains all nonconstant rational functions

For similarity by rational linear maps preserving the complete observed
diagram, the exceptional set inside the rational function field is countable
and consists entirely of constants. The conjugating maps between two
functions need not be involutions. For a nonconstant function and an
ordinary scalar admitting an interchange, the involution reverses centrality
and must change the arithmetic table.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y Z : Space S →+ Space S}

def SameOldOrbit (D : Old (Space S)) (X Y : Space S →+ Space S) : Prop :=
  ∃ j : Space S ≃ₗ[ℚ] Space S, (∀ x, j (X x) = Y (j x)) ∧
    ∀ {K : Type} [Fintype K] {P : Set (K → Space S)}, D.has P →
      ∀ v, v ∈ P ↔ j ∘ v ∈ P

theorem SameOldOrbit.symm (h : SameOldOrbit D X Y) : SameOldOrbit D Y X := by
  obtain ⟨j,e,fix⟩ := h
  refine ⟨j.symm,?_,?_⟩
  · intro x
    apply j.injective
    rw [j.apply_symm_apply,e,j.apply_symm_apply]
  intro K _ P hp v
  have eq : j ∘ (j.symm ∘ v) = v := funext fun _ => j.apply_symm_apply _
  have a := (fix hp (j.symm ∘ v)).symm
  rwa [eq] at a

theorem SameOldOrbit.trans (h : SameOldOrbit D X Y) (h' : SameOldOrbit D Y Z) :
    SameOldOrbit D X Z := by
  obtain ⟨j,e,fix⟩ := h
  obtain ⟨k,f,keep⟩ := h'
  refine ⟨j.trans k,fun x => (congrArg k (e x)).trans (f (j x)),?_⟩
  exact fun {_} [_] {_} hp v => (fix hp v).trans (keep hp (j ∘ v))

theorem Interchange.orbit {j : Space S ≃ₗ[ℚ] Space S} (h : Interchange D X Y j) :
    SameOldOrbit D X Y := ⟨j,h.forward,h.fixed⟩

end

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {z : RatFunc Dyadic.Field2}

theorem shearFunctions_like_shear (hz : CubicFunction.Nonconstant z) :
    SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu z) := by
  obtain ⟨A,ha,fa⟩ := witnesses u hu (codes I)
  obtain ⟨B,hb,fb⟩ := shearFunctions_exchange I u hu hz
  obtain ⟨c,hc⟩ := Dyadic.outside (ha.union hb)
  obtain ⟨j,hj⟩ := fa c (fun e => hc (.inl e))
  obtain ⟨k,hk⟩ := fb c (fun e => hc (.inr e))
  exact hj.toInterchange.orbit.trans hk.orbit.symm

theorem shearFunctions_homogeneous :
    ∃ bad : Set (RatFunc Dyadic.Field2), bad.Countable ∧
      (∀ z ∈ bad, ∃ c, z = RatFunc.C c) ∧
      (∀ z, z ∉ bad ↔
        SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu z)) ∧
      ∀ a ∉ bad, ∀ b ∉ bad, SameOldOrbit (observed I u hu)
        (shearFunctions I u hu a) (shearFunctions I u hu b) := by
  let bad := {z | ¬ SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu z)}
  have constant (a) (h : a ∈ bad) : ∃ c, a = RatFunc.C c := by
    by_contra ne
    exact h (shearFunctions_like_shear I u hu (fun c e => ne ⟨c,e⟩))
  have good (a) : a ∉ bad ↔
      SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu a) := not_not
  refine ⟨bad,?_,constant,good,fun a ha b hb =>
    ((good a).mp ha).symm.trans ((good b).mp hb)⟩
  obtain ⟨A,hA,h⟩ := witnesses u hu (codes I)
  apply (hA.image RatFunc.C).mono
  intro a ha
  obtain ⟨c,rfl⟩ := constant a ha
  refine ⟨c,?_,rfl⟩
  by_contra no
  obtain ⟨j,hj⟩ := h c no
  apply ha
  rw [shearFunctions_C]
  exact hj.toInterchange.orbit

theorem shearFunctions_reversal (hz : CubicFunction.Nonconstant z)
    {c : Dyadic.Field2} {j : V I u hu ≃ₗ[ℚ] V I u hu}
    (h : Interchange (observed I u hu) (shearFunctions I u hu z) (action I u hu c) j) :
    centerAt j (shearFunctions I u hu z) ∧ ¬ centerAt j (action I u hu c) ∧
      ¬ ∀ T ∈ arithmeticOperators I u hu, j ∘ T ∘ j.symm ∈ arithmeticOperators I u hu := by
  have noncentral : ¬ Central (ambient (model I u hu)) (shearFunctions I u hu z) := by
    intro e
    obtain ⟨b,hb⟩ := (shearFunctions_central_iff I u hu).mp e
    exact hz b hb
  have ordinary := central_ordinary I u hu c
  have hidden := (centerAt_iff j h.forward).mpr ordinary
  refine ⟨hidden,fun e => noncentral ((centerAt_iff j h.backward).mp e),?_⟩
  intro moves
  apply noncentral
  refine ⟨shearFunctions_graph I u hu z,?_⟩
  intro T ht x
  exact hidden.2 T ((presented_iff j T).mpr (moves T ht)) x

#print axioms SameOldOrbit.symm
#print axioms SameOldOrbit.trans
#print axioms shearFunctions_like_shear
#print axioms shearFunctions_homogeneous
#print axioms shearFunctions_reversal

end Graviterra.Gaussian
end

end ShearDyadicHomogeneity
