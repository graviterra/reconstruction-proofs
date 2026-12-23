module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Center
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Data.Fintype.Option
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Algebraic.Defs
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part09
public import TetraStereo.Gaussian.Part10
public import TetraStereo.Gaussian.Part14
public import TetraStereo.Gaussian.Part17
public import TetraStereo.Gaussian.Part19
public import TetraStereo.Gaussian.Part20

@[expose] public section

section ShearDyadicOverCenter

/-!
# Graviterra — full separation over an arbitrary central field

Every nonconstant rational function in the cubing generator has a full
rank difference from every old or central operator. Coefficients may come
from any field represented centrally in the arithmetic table, even when
their graphs have no given finite-stage representatives.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms CubicFunction

variable {V E K : Type} [AddCommGroup V] [Field K] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  (M : Setup H D C q U) (ρ : RatFunc K →+* AddMonoid.End V)

private def endOf {Y : V → V} (h : H.alg.has (ScalarTerms.graph Y)) : AddMonoid.End V where
  toFun := Y
  map_zero' := H.zero h
  map_add' x y := by
    have neg : Y (-y) = -Y y := by
      simpa only [zero_sub,show Y 0 = 0 from H.zero h] using graph_sub h 0 y
    simpa only [sub_neg_eq_add,neg] using graph_sub h x (-y)

private theorem constants (hc : ∀ a, Central H (ρ (RatFunc.C a)))
    (L : AddMonoid.End V) (hl : H.alg.has (ScalarTerms.graph L)) (a : K) :
    L * ρ (RatFunc.C a) = ρ (RatFunc.C a) * L :=
  AddMonoidHom.ext (fun x => ((hc a).2 L hl x).symm)

include M in
theorem separation (hρ : Family H (fun z => ρ z)) (hc : ∀ a, Central H (ρ (RatFunc.C a)))
    (hx : ∀ i, ρ RatFunc.X ^ (3^i) = U i)
    {z : RatFunc K} (hz : Nonconstant z)
    {Y : V → V} (h : D.has (ScalarTerms.graph Y) ∨ Central H Y) : Gap S Y (ρ z) := by
  have hy : H.alg.has (ScalarTerms.graph Y) := h.elim M.old (fun h => h.1)
  let B := endOf hy
  have b : Coefficient H D B := admissible M.old h
  have x0 : ρ RatFunc.X = U 0 := by simpa using! hx 0
  have step : B * ρ RatFunc.X = ρ RatFunc.X ^ (3^0) * B := by
    erw [hx 0,x0]
    exact AddMonoidHom.ext (b.stable _ (M.joint.has (.inr 0)) (M.keepU 0))
  have stable : Stable (fun z => ρ z) (ScalarTerms.graph Y) := by
    intro w v hv
    have e := CubicFunction.transport ρ 0 B (constants ρ hc B hy) step w
    rw [variablePower_zero] at e
    exact (DFunLike.congr_fun e (v false)).trans (congrArg (ρ w) hv)
  apply full_gap M.ranks hy (X := ρ z) (hρ.has z)
  apply no_agreement M.ranks hρ hy stable (graph_vertical hy)
    (fun i => variablePower i z) (orbit_injective hz) z
  intro i
  obtain ⟨L,hl,ho,hu,_⟩ := M.orbit i
  let Z : AddMonoid.End V := L.toAddMonoidHom
  have s : Z * ρ RatFunc.X = ρ RatFunc.X ^ (3^i) * Z := by
    erw [hx i,x0]
    exact AddMonoidHom.ext hu
  have eq := CubicFunction.transport ρ i Z (constants ρ hc Z hl) s z
  exact move_agreement M.ranks hl hy
    (fun v hv => (b.stable Z hl ho (v false)).trans (congrArg L hv))
    (X := ρ z) (Y := ρ (variablePower i z)) (hρ.has z) (DFunLike.congr_fun eq)

def cubeTower (X : AddMonoid.End V) (i : ℕ) : AddMonoid.End V := X ^ (3^i)

include M in
theorem over_center (f : K →+* AddMonoid.End V) (hf : ∀ a, Central H (f a))
    (powers : ∀ i, cubeTower (U 0) i = U i) :
    ∃ r : RatFunc K →+* AddMonoid.End V, r RatFunc.X = U 0 ∧
      (∀ a, r (RatFunc.C a) = f a) ∧ Family H (fun z => r z) ∧
      ∀ z, Nonconstant z → ∀ Y : V → V,
        D.has (ScalarTerms.graph Y) ∨ Central H Y → Gap S Y (r z) := by
  obtain ⟨r,rx,rc,F⟩ := extension M f (fun a => admissible M.old (.inr (hf a)))
  have c (a : K) : Central H (r (RatFunc.C a)) := by rw [rc]; exact hf a
  have x (i : ℕ) : r RatFunc.X ^ (3^i) = U i := by rw [rx]; exact powers i
  exact ⟨r,rx,rc,F,fun _ hz _ h => separation M r F c x hz h⟩

#print axioms separation
#print axioms over_center

end Graviterra.Shear.OrbitTest
end

end ShearDyadicOverCenter

section ShearDyadicRelative

/-!
# Graviterra — the coefficient and comparison fields may differ

A central field of coefficients acts on the old diagram. Its rational
functions in the shear then act there as well. Every nonconstant function
admits the same comparison scheme with the original field. In particular
no embedding between the two fields is required.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms CubicFunction Polynomial
open scoped nonZeroDivisors

variable {V E K : Type} [AddCommGroup V] [Field K] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  (ρ : RatFunc K →+* AddMonoid.End V)
  (F : Family H (fun z => ρ z))

local notation "ι" => algebraMap K[X] (RatFunc K)

theorem field_bijective {z : RatFunc K} (hz : z ≠ 0) : Bijective (ρ z) := by
  have L : LeftInverse (ρ z⁻¹) (ρ z) := by
    intro x
    change (ρ z⁻¹ * ρ z) x = x
    rw [← _root_.map_mul,inv_mul_cancel₀ hz,_root_.map_one]
    rfl
  have R : RightInverse (ρ z⁻¹) (ρ z) := by
    intro x
    change (ρ z * ρ z⁻¹) x = x
    rw [← _root_.map_mul,mul_inv_cancel₀ hz,_root_.map_one]
    rfl
  exact ⟨L.injective,R.surjective⟩

include F in
theorem keep {I : Type} [Fintype I] (T : Ranks H) {P : Set (I → V)} (hp : H.alg.has P)
    (hc : ∀ a, ∀ v ∈ P, ρ (RatFunc.C a) ∘ v ∈ P)
    (hx : ∀ v ∈ P, ρ RatFunc.X ∘ v ∈ P) (z : RatFunc K) :
    ∀ v ∈ P, ρ z ∘ v ∈ P := by
  have polynomial_keep (p : K[X]) : ∀ v ∈ P, ρ (ι p) ∘ v ∈ P := by
    induction p using Polynomial.induction_on with
    | C a => exact hc a
    | add p q h g =>
      intro v hv
      rw [_root_.map_add,_root_.map_add]
      have t := H.diff hp (h v hv) (H.diff hp (H.zero hp) (g v hv))
      rw [zero_sub,sub_neg_eq_add] at t
      exact t
    | monomial k a ih =>
      rw [pow_succ,← mul_assoc,_root_.map_mul _ _ X,RatFunc.algebraMap_X,_root_.map_mul]
      exact fun v hv => ih _ (hx v hv)
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * ι q.val = ι p at e
  have hq : ι q.val ≠ 0 := fun hz => mem_nonZeroDivisors_iff_ne_zero.mp q.property
    (RatFunc.algebraMap_injective K (hz.trans (_root_.map_zero _).symm))
  let L := AddEquiv.ofBijective (ρ (ι q.val)) (field_bijective ρ hq)
  have eq := stabilized T (L := L) (F.has _) hp (polynomial_keep q.val)
  intro v hv
  obtain ⟨w,hw,he⟩ := eq.symm.subset (polynomial_keep p v hv)
  have same : w = ρ z ∘ v := by
    funext i
    apply L.injective
    refine (congrFun he i).trans ?_
    change ρ (ι p) (v i) = (ρ (ι q.val) * ρ z) (v i)
    rw [← _root_.map_mul,mul_comm,e]
  rwa [← same]

variable (M : Setup H D C q U)

include M F in
theorem relative
    (base : ∀ c, Central H (C c)) (hc : ∀ a, Central H (ρ (RatFunc.C a)))
    (hx : ∀ i, ρ RatFunc.X ^ (3^i) = U i) (stable : ∀ z, Preserves D (ρ z))
    {z : RatFunc K} (hz : Nonconstant z) :
    Setup H D C q (CubicFunction.orbit ρ z) := by
  have x0 : ρ RatFunc.X = U 0 := by simpa using! hx 0
  have sep (a : E) (i : ℕ) (x : V) (e : C a x = ρ (variablePower i z) x) : x = 0 := by
    have g := separation M ρ F hc hx (nonconstant_orbit hz i) (Y := C a) (.inr (base a))
    apply g.invertible.1
    change C a x - ρ (variablePower i z) x = C a 0 - ρ (variablePower i z) 0
    rw [e,sub_self,_root_.map_zero,_root_.map_zero,sub_zero]
  have joint : Family H (mix C q (CubicFunction.orbit ρ z)) := by
    constructor
    · rintro (i|i)
      · exact M.ordinary.has (q i)
      exact F.has _
    · rintro (i|i) (j|j)
      · exact M.ordinary.commute (q i) (q j)
      · exact (base (q i)).2 _ (F.has _)
      · exact fun x => ((base (q j)).2 _ (F.has _) x).symm
      exact F.commute _ _
    rintro (i|i) (j|j) h
    · exact M.ordinary.sep _ _ (M.inj.ne (fun e => h (congrArg Sum.inl e)))
    · exact sep _ _
    · exact fun x e => sep _ _ x e.symm
    exact F.sep _ _ ((orbit_injective hz).ne (fun e => h (congrArg Sum.inr e)))
  refine ⟨M.ranks,M.old,M.inj,M.ordinary,joint,?_,M.keepC,fun i => stable _,?_⟩
  · exact fun c i => (base c).2 _ (F.has _)
  intro i
  obtain ⟨L,hl,ho,hu,hL⟩ := M.orbit i
  refine ⟨L,hl,ho,?_,hL⟩
  let Z : AddMonoid.End V := L.toAddMonoidHom
  have s : Z * ρ RatFunc.X = ρ RatFunc.X ^ (3^i) * Z := by
    erw [hx i,x0]
    exact AddMonoidHom.ext hu
  have comm (a : K) : Z * ρ (RatFunc.C a) = ρ (RatFunc.C a) * Z :=
    AddMonoidHom.ext (fun x => ((hc a).2 L hl x).symm)
  rw [orbit_zero]
  exact DFunLike.congr_fun (CubicFunction.transport ρ i Z comm s z)

#print axioms field_bijective
#print axioms keep
#print axioms relative

end Graviterra.Shear.OrbitTest
end

end ShearDyadicRelative

section HatImage

/-!
# Graviterra — presenting finite stage subgroups by square matrices

Over a product of copies of the same finite cyclic group, every subgroup is
the image of an endomorphism. Work with a stronger statement stable under
products. First cover the first projection of the image, then its kernel.
There is no assumption that the subgroup is a direct summand.
-/

noncomputable section
namespace Graviterra.Hat

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

structure Presents (n : ℕ) (A : Type) [AddCommGroup A] : Prop where
  killed : ∀ a : A, n • a = 0
  covers : ∀ {X : Type} [AddCommGroup X], (∀ x : X, n • x = 0) →
    ∀ f : X →+ A, ∃ g : A →+ X, ∀ x : X, ∃ a : A, f (g a) = f x

theorem Presents.cyclic (n : ℕ) : Presents n (ZMod n) where
  killed := by intro a; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  covers := by
    intro X _ hk f
    obtain ⟨c,hc⟩ := IsAddCyclic.exists_generator (α := f.range)
    obtain ⟨b,hb⟩ := c.property
    let z : ℤ →+ X := { toFun := fun k => k • b
                        map_zero' := zero_smul _ _
                        map_add' := fun k l => add_smul k l b }
    have hz : z n = 0 := by
      change (n : ℤ) • b = 0
      rw [natCast_zsmul, hk]
    refine ⟨ZMod.lift n ⟨z,hz⟩,fun x => ?_⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hc ⟨f x,⟨x,rfl⟩⟩)
    refine ⟨(k : ZMod n),?_⟩
    rw [ZMod.lift_coe]
    change f (k • b) = f x
    rw [map_zsmul,hb]
    exact congrArg Subtype.val hk

theorem Presents.prod (ha : Presents n A) (hb : Presents n B) : Presents n (A × B) where
  killed u := Prod.ext (ha.killed u.1) (hb.killed u.2)
  covers := by
    intro X _ hk f
    let p := (AddMonoidHom.fst A B).comp f
    let q := (AddMonoidHom.snd A B).comp f
    obtain ⟨u,hu⟩ := ha.covers hk p
    have hk' : ∀ t : p.ker, n • t = 0 := fun t => Subtype.ext (hk t.val)
    obtain ⟨v,hv⟩ := hb.covers hk' (q.comp p.ker.subtype)
    let g : A × B →+ X :=
      u.comp (AddMonoidHom.fst A B) + (p.ker.subtype.comp v).comp (AddMonoidHom.snd A B)
    refine ⟨g,fun x => ?_⟩
    obtain ⟨a,ha⟩ := hu x
    let t : p.ker := ⟨x-u a,by rw [AddMonoidHom.mem_ker,map_sub,ha,sub_self]⟩
    obtain ⟨b,hb⟩ := hv t
    refine ⟨(a,b),Prod.ext ?_ ?_⟩
    · change p (u a + (v b).val) = p x
      rw [map_add,ha,show p (v b).val = 0 from (v b).property,add_zero]
    change q (u a + (v b).val) = q x
    change q (v b).val = q (x-u a) at hb
    rw [map_add,hb,map_sub,add_sub_cancel]

theorem Presents.equiv (ha : Presents n A) (e : A ≃+ B) : Presents n B where
  killed b := by
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [← map_nsmul,ha.killed,map_zero]
  covers := by
    intro X _ hk f
    obtain ⟨g,hg⟩ := ha.covers hk (e.symm.toAddMonoidHom.comp f)
    refine ⟨g.comp e.symm.toAddMonoidHom,fun x => ?_⟩
    obtain ⟨a,ha⟩ := hg x
    refine ⟨e a,?_⟩
    change f (g (e.symm (e a))) = _
    rw [e.symm_apply_apply]
    exact e.symm.injective ha

theorem Presents.power (ha : Presents n A) (I : Type) [Finite I] : Presents n (I → A) := by
  refine Finite.induction_empty_option (P := fun J => Presents n (J → A)) ?_ ?_ ?_ I
  · exact fun e h => h.equiv (AddEquiv.arrowCongr e (AddEquiv.refl _))
  · refine ⟨fun a => Subsingleton.elim _ _,?_⟩
    intro X _ _ f
    exact ⟨0,fun x => ⟨0,Subsingleton.elim _ _⟩⟩
  intro J _ h
  let e : (Option J → A) ≃+ A × (J → A) := {
    toFun := fun x => (x none,x ∘ some)
    invFun := fun x j => Option.elim j x.1 x.2
    left_inv := by intro x; funext j; cases j <;> rfl
    right_inv := by intro x; rfl
    map_add' := by intros; rfl }
  exact (ha.prod h).equiv e.symm

theorem Presents.image (ha : Presents n A) (P : AddSubgroup A) :
    ∃ f : A →+ A, f.range = P := by
  obtain ⟨g,hg⟩ := ha.covers (X := P) (fun x => Subtype.ext (ha.killed x.val)) P.subtype
  refine ⟨P.subtype.comp g,?_⟩
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact (g a).property
  intro hx
  exact hg ⟨x,hx⟩

#print axioms Presents.cyclic
#print axioms Presents.prod
#print axioms Presents.power
#print axioms Presents.image

end Graviterra.Hat

end
end HatImage

section HatMatrix

/-!
# Graviterra — simultaneous matrix presentations of arithmetic hats

Present every stage subgroup as a square image. Each matrix entry lifts
to the quotient. A map commuting with these individual lifts preserves
the image of the whole matrix, hence every arithmetic hat.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function

variable {S : System} {I J : Type}

/-- Every stage is presented over one cyclic ring, with the modulus
allowed to change with the stage. -/
def Presented (S : System) : Prop := ∀ n, ∃ m, Presents m (S.V n)

variable [DecidableEq I]

def entry (F : Maps S I J) (i : I) (j : J) : Operators S := fun n =>
  (Pi.evalAddMonoidHom (fun _ : J => S.V n) j).comp
    ((F n).comp (AddMonoidHom.single (fun _ : I => S.V n) i))

variable [Fintype I]

def matrixAction (F : Maps S I J) (x : I → Space S) (j : J) :=
  ∑ i, liftEnd S (entry F i j) (x i)

theorem matrix_compatible (F : Maps S I J) : Compatible F (matrixAction F) := by
  intro f
  funext j
  let r : I → Raw S := fun i n w => F n (Pi.single i (f n w i)) j
  change (∑ i, realize S (r i)) = realize S (fun n w => F n (f n w) j)
  rw [← map_sum]
  apply congrArg (realize S)
  funext n w
  rw [Finset.sum_apply, Finset.sum_apply]
  change (∑ i, F n (Pi.single i (f n w i)) j) = _
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

theorem matrix_presentation (h : Presented S) (P : Label S I) :
    ∃ F : Maps S I I, hat P = range (matrixAction F) := by
  have hi (n) : ∃ T : (I → S.V n) →+ (I → S.V n), T.range = P n := by
    obtain ⟨m,hm⟩ := h n
    exact (hm.power I).image (P n)
  choose F hF using hi
  have he : push F ⊤ = P := funext fun n => (F n).range_eq_map.symm.trans (hF n)
  refine ⟨F,?_⟩
  rw [← he,hat_push F (matrix_compatible F),hat_top,image_univ]

omit [DecidableEq I] in
theorem matrix_preserve (h : Presented S) (T : AddMonoid.End (Space S))
    (hc : ∀ A : Operators S, ∀ x, T (liftEnd S A x) = liftEnd S A (T x))
    (P : Label S I) (x : I → Space S) (hx : x ∈ hat P) : T ∘ x ∈ hat P := by
  classical
  obtain ⟨F,he⟩ := matrix_presentation h P
  rw [he] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  refine ⟨T ∘ y,funext fun j => ?_⟩
  change (∑ i, liftEnd S (entry F i j) (T (y i))) =
    T (∑ i, liftEnd S (entry F i j) (y i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (hc _ _).symm

#print axioms matrix_compatible
#print axioms matrix_presentation
#print axioms matrix_preserve

end Graviterra.Hat

end
end HatMatrix

section HatMutual

/-!
# Graviterra — the two arithmetic algebras are mutual commutants

In all rational endomorphisms of the arithmetic function space, the
preservers of every hat and the maps with hat graphs are mutual commutants.
The reverse direction uses stage presentations. Already the lifted sequences
of finite endomorphisms have the entire graph algebra as bicommutant.
-/

noncomputable section
namespace Graviterra.Hat

open Set ScalarTerms

variable (S : System) [Module ℚ (Space S)]

def preservers : Set (Module.End ℚ (Space S)) := {T | EndPreserves (table S) T}

def graphs : Set (Module.End ℚ (Space S)) := {T | Named (graph T)}

def stageLinear (A : Operators S) : Module.End ℚ (Space S) :=
  { liftEnd S A with map_smul' := map_rat_smul (liftEnd S A) }

def lifts : Set (Module.End ℚ (Space S)) := range (stageLinear S)

theorem lifts_subset : lifts S ⊆ graphs S := by
  rintro _ ⟨A,rfl⟩
  exact has_graph S A

theorem preservers_commutant : (preservers S).centralizer = graphs S := by
  ext T
  change _ ↔ Named (graph T)
  rw [← arithmetic_commutant]
  constructor
  · intro h F hf x
    exact LinearMap.congr_fun (h F hf) x
  intro h F hf
  exact LinearMap.ext (h F hf)

theorem lifts_commutant (h : Presented S) : (lifts S).centralizer = preservers S := by
  apply Set.Subset.antisymm
  · intro T hT I _ P hp x hx
    obtain ⟨Q,rfl⟩ := (show Named P from hp)
    refine matrix_preserve h T.toAddMonoidHom ?_ Q x hx
    intro A u
    exact (LinearMap.congr_fun (hT (stageLinear S A) (mem_range_self A)) u).symm
  intro T hT F hf
  have hF := lifts_subset S hf
  rw [← preservers_commutant] at hF
  exact (hF T hT).symm

theorem graphs_commutant (h : Presented S) : (graphs S).centralizer = preservers S := by
  rw [← preservers_commutant,← lifts_commutant S h,centralizer_centralizer_centralizer]

theorem bicommutant (h : Presented S) :
    (preservers S).centralizer.centralizer = preservers S ∧
    (graphs S).centralizer.centralizer = graphs S ∧
    (lifts S).centralizer.centralizer = graphs S := by
  rw [preservers_commutant,graphs_commutant S h,lifts_commutant S h,preservers_commutant]
  exact ⟨rfl,rfl,rfl⟩

#print axioms preservers_commutant
#print axioms lifts_commutant
#print axioms graphs_commutant
#print axioms bicommutant

end Graviterra.Hat

end
end HatMutual

section HatGaussian

/-!
# Graviterra — the exact bicommutant for Gaussian arithmetic hats

The exterior stage with any nonempty finite set of frames is a power
of one cyclic group. The rational module structure is produced from the
verified integer defect estimates for the actual shear stages.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Set

theorem stage_presented (N m : ℕ) : Presents (2^N) (Shear.Stage N m) := by
  induction m with
  | zero => exact Presents.cyclic (2^N)
  | succ m ih =>
    have pair := ih.prod ih
    have half := pair.prod pair
    exact half.prod half

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_presented : Presented (Shear.gaussian I u hu) :=
  fun n => ⟨2^(Shear.depth n),(stage_presented (Shear.depth n) (Shear.slots n)).power I⟩

theorem gaussian_bicommutant :
    let S := Shear.gaussian I u hu
    letI := rational S (regular_int S (Shear.stageShear I u hu) (Shear.regular I u hu))
    (preservers S).centralizer = graphs S ∧
    (graphs S).centralizer = preservers S ∧
    (preservers S).centralizer.centralizer = preservers S ∧
    (graphs S).centralizer.centralizer = graphs S ∧
    (lifts S).centralizer.centralizer = graphs S := by
  let S := Shear.gaussian I u hu
  let _ := rational S (regular_int S (Shear.stageShear I u hu) (Shear.regular I u hu))
  have h := gaussian_presented I u hu
  exact ⟨preservers_commutant S,graphs_commutant S h,bicommutant S h⟩

#print axioms stage_presented
#print axioms gaussian_presented
#print axioms gaussian_bicommutant

end Graviterra.Hat

end
end HatGaussian

section ShearDyadicUniversal

/-!
# Graviterra — arbitrary central coefficient fields on the Gaussian quotient

The coefficient field K need not be dyadic, or even comparable with the
ordinary field by inclusion. Each central field action extends faithfully
to K(X) with X the original shear. Every nonconstant rational function
has a full-rank difference from all observed or central operators, yet
admits an actual involution exchanging it with all but countably many
ordinary dyadic scalars. The exceptional set may depend on the function.

There is also an operator-valued polynomial theorem. Lower coefficients
may be arbitrary observed or central graphs and need not commute with
one another. Only the leading coefficient must be injective.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable Cardinal
open scoped Cardinal
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {K : Type} [Field K]

theorem operator_polynomial {d : ℕ} (A : Fin (d+1) → AddMonoid.End (V I u hu))
    (coeff : ∀ i, (observed I u hu).has (ScalarTerms.graph (A i)) ∨
      Central (ambient (model I u hu)) (A i))
    (top : Injective (A (Fin.last d))) {z : RatFunc Dyadic.Field2}
    (hz : CubicFunction.Nonconstant z) :
    Bijective (∑ i, A i * (shearFunctions I u hu z) ^ i.val : AddMonoid.End (V I u hu)) := by
  have M := shearFunctions_experiment I u hu hz
  have inv := OrbitTest.invertible A M (fun i => OrbitTest.admissible M.old (coeff i)) top
  rw [CubicFunction.orbit_zero] at inv
  exact inv

omit [Module ℚ (V I u hu)] in
theorem central_polynomial (f : K →+* AddMonoid.End (V I u hu))
    (hf : ∀ a, Central (ambient (model I u hu)) (f a))
    (p : Polynomial K) (hp : p ≠ 0) :
    Bijective (p.eval₂ f (shear I u hu) : AddMonoid.End (V I u hu)) := by
  let _ := scalars I u hu
  have M := experiment I u hu
  have inv := OrbitTest.bijective M f (fun a => OrbitTest.admissible M.old (.inr (hf a))) p hp
  simpa only [Cubic.orbit,pow_zero,pow_one] using inv

structure CentralExtension (f : K →+* AddMonoid.End (V I u hu))
    (ρ : RatFunc K →+* AddMonoid.End (V I u hu)) : Prop where
  faithful : Injective ρ
  generator : ρ RatFunc.X = shear I u hu
  constants : ∀ a, ρ (RatFunc.C a) = f a
  family : Family (ambient (model I u hu)) (fun z => ρ z)
  units : ∀ z, z ≠ 0 → Bijective (ρ z)
  fixed : ∀ {J : Type} [Fintype J] (P : Label (model I u hu) J),
    (∀ v ∈ hat P, shear I u hu ∘ v ∈ hat P) →
    ∀ z, z ≠ 0 → (fun v => ρ z ∘ v) '' hat P = hat P
  gap : ∀ z, CubicFunction.Nonconstant z → ∀ Y : V I u hu → V I u hu,
    (observed I u hu).has (ScalarTerms.graph Y) ∨ Central (ambient (model I u hu)) Y →
      Gap (ranked (model I u hu)) Y (ρ z)
  exchange : ∀ z, CubicFunction.Nonconstant z → ∃ bad : Set Dyadic.Field2,
    bad.Countable ∧ ∀ c ∉ bad, ∃ j, Interchange (observed I u hu) (ρ z) (action I u hu c) j

theorem over_every_central_field (f : K →+* AddMonoid.End (V I u hu))
    (hf : ∀ a, Central (ambient (model I u hu)) (f a)) :
    ∃ ρ : RatFunc K →+* AddMonoid.End (V I u hu), CentralExtension I u hu f ρ := by
  have M := experiment I u hu
  obtain ⟨ρ,rx,rc,F,gap⟩ := OrbitTest.over_center M f hf
    (by intro i; simp only [Cubic.orbit,OrbitTest.cubeTower,pow_zero,pow_one])
  simp only [Cubic.orbit,pow_zero,pow_one] at rx
  have c (a : K) : Central (ambient (model I u hu)) (ρ (RatFunc.C a)) := by
    rw [rc]
    exact hf a
  have x (i : ℕ) : ρ RatFunc.X ^ (3^i) = Cubic.orbit (shear I u hu) i := by
    rw [rx]
    rfl
  have keeps {J : Type} [Fintype J] (P : Set (J → V I u hu))
      (hp : (ambient (model I u hu)).alg.has P) (hx : ∀ v ∈ P, shear I u hu ∘ v ∈ P)
      (z : RatFunc K) : ∀ v ∈ P, ρ z ∘ v ∈ P := by
    refine OrbitTest.keep ρ F M.ranks hp ?_ ?_ z
    · obtain ⟨Q,rfl⟩ := hp
      exact fun a => matrix_preserve (gaussian_presented I u hu) (ρ (RatFunc.C a))
        (fun T => (c a).2 _ (has_graph _ T)) Q
    rw [rx]
    exact hx
  have old (z : RatFunc K) : Preserves (observed I u hu) (ρ z) := by
    intro J _ P hp
    exact keeps P (M.old hp) (keep_shear u hu (codes I) hp) z
  refine ⟨ρ,?_,rx,rc,F,fun _ => OrbitTest.field_bijective ρ,?_,gap,?_⟩
  · let _ := space_nontrivial (model I u hu)
    obtain ⟨v,hv⟩ := exists_ne (0 : V I u hu)
    let : Nontrivial (AddMonoid.End (V I u hu)) :=
      ⟨1,0,fun e => hv (DFunLike.congr_fun e v)⟩
    exact ρ.injective
  · intro J _ P hx z hz
    apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact keeps _ ⟨P,rfl⟩ hx z v hv
    intro v hv
    refine ⟨_,keeps _ ⟨P,rfl⟩ hx z⁻¹ v hv,?_⟩
    funext i
    change (ρ z * ρ z⁻¹) (v i) = v i
    rw [← map_mul,mul_inv_cancel₀ hz,map_one]
    rfl
  intro z hz
  have N := OrbitTest.relative ρ F M (central_ordinary I u hu) c x old hz
  obtain ⟨bad,hb,result⟩ := direct N ℚ (ScalarGenerated.dense (data u hu (codes I)))
    (ScalarGenerated.lin (data u hu (codes I))) aleph0_lt_continuum (space_sum (model I u hu))
  refine ⟨bad,hb,?_⟩
  intro b h
  have sw := (result b h).2
  rw [CubicFunction.orbit_zero] at sw
  exact actual N.old (F.has z) (Dyadic.arithmetic (dyadic I u hu) b) sw

#print axioms operator_polynomial
#print axioms central_polynomial
#print axioms over_every_central_field

end Graviterra.Gaussian
end

end ShearDyadicUniversal

section ScalarVisible

/-!
# Graviterra — the countable field detected by a Gaussian test family

We work with any selected subfamily of the actual tests. No equality
between the central rings of different subfamilies is presumed. The
field of visible constants is exactly the ordinary actions commuting
with all involutions preserving that family's completed observations.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Set Hat Shear ScalarTerms ScalarTable ScalarGenerated Reconstruction

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def visible := coefficients (action I u hu) (observed I u hu)

theorem visible_iff (c : Dyadic.Field2) : c ∈ visible I u hu ↔
    (observed I u hu).has (ScalarTerms.graph (action I u hu c)) :=
  coefficient_graph _ (ScalarGenerated.incl (data u hu (codes I)))
    (contains_observed I u hu).linear (contains_observed I u hu).rankClosed c

theorem visible_countable : (↑(visible I u hu) : Set Dyadic.Field2).Countable := by
  obtain ⟨bad,hb,f⟩ := witnesses u hu (codes I)
  apply hb.mono
  intro c hc
  by_contra h
  obtain ⟨J,w⟩ := f c h
  exact no_partner_graph u hu w ((visible_iff I u hu c).mp hc)

variable {I} {A : Type} (B : A → Frames I) (p : A → Tests I)

def selected : Reconstruction.Raw (model I u hu) where
  tests := range (fun a => hat (testLabel (B a) (p a) Unit u hu))
  valid := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

theorem selected_le {K : Type} [Fintype K] {P : Set (K → V I u hu)}
    (hp : (selected u hu B p).completed.has P) : (bare I u hu).has P := by
  have h := contains_bare I u hu
  apply (selected u hu B p).minimal h.linear h.rankClosed _ hp
  rintro _ ⟨a,rfl⟩
  exact h.scores (B a) (p a)

def fieldOf := coefficients (action I u hu) (selected u hu B p).completed
def rawField := coefficients (action I u hu) (selected u hu B p).finite

theorem fieldOf_iff (c : Dyadic.Field2) : c ∈ fieldOf u hu B p ↔
    (selected u hu B p).completed.has (ScalarTerms.graph (action I u hu c)) :=
  coefficient_completed _ _ c

theorem recovered_by_involutions (c : Dyadic.Field2) : c ∈ fieldOf u hu B p ↔
    ∀ g ∈ endRing (selected u hu B p).inside, g*g = 1 →
      Commute (asLinear (action I u hu c)) g :=
  coefficient_fixed _ _ c

theorem raw_recovered_by_involutions (c : Dyadic.Field2) : c ∈ rawField u hu B p ↔
    ∀ g ∈ endRing (selected u hu B p).inc, g*g = 1 →
      Commute (asLinear (action I u hu c)) g :=
  coefficient_fixed _ _ c

theorem raw_le : rawField u hu B p ≤ fieldOf u hu B p := coefficient_le _ _

theorem field_le : fieldOf u hu B p ≤ visible I u hu := by
  intro c hc
  exact (visible_iff I u hu c).mpr (bare_observed u hu
    (selected_le u hu B p ((fieldOf_iff u hu B p c).mp hc)))

theorem field_countable : (↑(fieldOf u hu B p) : Set Dyadic.Field2).Countable :=
  (visible_countable I u hu).mono (field_le u hu B p)

theorem raw_countable : (↑(rawField u hu B p) : Set Dyadic.Field2).Countable :=
  (field_countable u hu B p).mono (raw_le u hu B p)

theorem selected_gap {Y : V I u hu → V I u hu}
    (h : CommutesWith (selected u hu B p).completed ℚ Y) :
    Gap (ranked (model I u hu)) Y (shear I u hu) :=
  old_gap u hu (selected_le u hu B p (((selected u hu B p).completed_commutant Y).mp h))

#print axioms visible_iff
#print axioms visible_countable
#print axioms selected_le
#print axioms fieldOf_iff
#print axioms recovered_by_involutions
#print axioms raw_recovered_by_involutions
#print axioms raw_le
#print axioms field_countable
#print axioms raw_countable
#print axioms selected_gap

end Graviterra.Gaussian
end

end ScalarVisible

section ScalarTranscendence

/-!
# Graviterra — algebraic targets cannot be conjugate to the shear

No extension of ranks is assumed for the conjugator. It merely fixes the
indicated old graphs. The obstruction applies to the visible part of
any central field action and to every ordinary algebraic target.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable Polynomial

section
variable {A : Type} [Ring A] {K : Type} [Field K]

theorem transport_eval (f : K →+* A) {L x y : A}
    (hc : ∀ a, L * f a = f a * L) (h : L * x = y * L) (p : K[X]) :
    L * p.eval₂ f x = p.eval₂ f y * L := by
  have pow (n : ℕ) : L * x^n = y^n * L := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,h,mul_assoc]
  rw [eval₂_eq_sum_range,eval₂_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_assoc,hc,mul_assoc,pow,mul_assoc]
end

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {K E : Type} [Field K] [Field E] [Algebra K E]

theorem necessary (f : E →+* AddMonoid.End (V I u hu))
    (central : ∀ a : K, Central (ambient (model I u hu)) (f (algebraMap K E a)))
    (seen : ∀ a : K, (observed I u hu).has (ScalarTerms.graph (f (algebraMap K E a))))
    {c : E} (h : SameOldOrbit (observed I u hu) (shear I u hu) (f c)) :
    Transcendental K c := by
  rintro ⟨p,hp,hc⟩
  obtain ⟨J,hj,fix⟩ := h
  let L : AddMonoid.End (V I u hu) := J.toLinearMap.toAddMonoidHom
  let g := f.comp (algebraMap K E)
  have comm (a) : L * g a = g a * L := by
    apply AddMonoidHom.ext
    intro x
    exact ((fix (seen a) (ScalarLift.pair x (g a x))).mp rfl).symm
  have conj : L * shear I u hu = f c * L := AddMonoidHom.ext hj
  have eq := transport_eval (A := AddMonoid.End (V I u hu)) (L := L)
    (x := shear I u hu) (y := f c) g comm conj p
  have ev : p.eval₂ g (f c) = 0 := by
    change p.eval₂ (f.comp (algebraMap K E)) (f c) = 0
    rw [← hom_eval₂]
    change f (aeval c p) = 0
    rw [hc,_root_.map_zero]
  rw [ev] at eq
  have bij := central_polynomial I u hu g central p hp
  let _ := space_nontrivial (model I u hu)
  obtain ⟨v,hv⟩ := exists_ne (0 : V I u hu)
  obtain ⟨w,hw⟩ := bij.2 v
  have hz : J (p.eval₂ g (shear I u hu) w) = 0 := DFunLike.congr_fun eq w
  rw [hw] at hz
  exact hv (J.injective (hz.trans J.map_zero.symm))

variable (I u hu)
theorem visible_transcendental {c : Dyadic.Field2}
    (h : SameOldOrbit (observed I u hu) (shear I u hu) (action I u hu c)) :
    Transcendental (visible I u hu) c := by
  apply necessary (action I u hu) (fun _ => central_ordinary I u hu _) _ h
  exact fun a => (visible_iff I u hu a.val).mp a.property

#print axioms transport_eval
#print axioms necessary
#print axioms visible_transcendental

end Graviterra.Gaussian
end

end ScalarTranscendence

section ScalarSevenLaw

/-!
# Graviterra — one real law for each marked Gaussian operator

The theorem is on the original seven-reading space and uses every
observed predicate. An additional total map must have an arithmetic
graph and preserve the old diagram. No center computation or simple
decomposition is assumed.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration MeasureTheory

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X U : Space S →+ Space S}

structure MarkedLaw (D : Old (Space S)) (U X : Space S →+ Space S)
    (μ : Measure ℝ) : Prop where
  represents : RealDegree.Represents μ (History.curve D X)
  optimal : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 → ∀ (J : Type) [Fintype J],
    IsGreatest {v : ℝ | ∃ P : Set (Index (n+1) J → Space S), D.has P ∧ profit X t P = v}
      ((Fintype.card J : ℝ)*(∫ d, max (((n:ℝ)+1+t)-d) 0 ∂μ))
  integer : ∀ n : ℕ, potential D X n = ∫ d, max (((n:ℝ)+1)-d) 0 ∂μ
  onset : ∀ q : ℝ, μ (Iio q) = 0 ↔ q * rate D X ≤ 1
  named : D.has (ScalarTerms.graph X) ↔ μ = Measure.dirac 1
  nearest : IsLeast {a : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
    ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = a}
      (1 - ∫ d, max (2-d) 0 ∂μ)
  vectors : SameOldOrbit D U X ↔ μ = 0
  scores : Agrees (ranked S) D U X ↔ μ = 0
  no_prediction : rate D X = 0 ↔ μ = 0

theorem unique_law (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) :
    ∃! μ, MarkedLaw D U X μ := by
  have h := History.real_law hd cl keep
  have a := History.avoids_iff hd cl l hx keep
  have b := orbit_tests hd l cl hu hx
  have g : SameOldOrbit D U X ↔ History.law D X hd cl keep = 0 :=
    b.quotient.trans ⟨fun h => a.mp h.2,fun e => ⟨keep,a.mpr e⟩⟩
  refine ⟨_,⟨h,?_,?_,History.first_mass hd cl l hx keep hu,
    History.graph_iff hd cl l hx keep,History.distance hd cl l hx keep,
    g,b.scores.symm.trans g,(rate_zero hd cl l hu hx keep).trans a⟩,
    fun _ c => c.represents.unique h⟩
  · intro n t ht J _
    rw [← h.formula]
    exact History.optimal_width hd cl l hx keep ht n J
  intro n
  exact (History.integer hd cl hx keep l n).symm.trans (h.formula _)

end

namespace Seven
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem marked :
    letI := scalars Γ u hu
    ∀ X : W u hu →+ W u hu, (ambient (model Γ u hu)).alg.has (ScalarTerms.graph X) →
      Preserves (observed Γ u hu) X → ∃! μ, MarkedLaw (observed Γ u hu) (U u hu) X μ := by
  let _ := scalars Γ u hu
  intro X hx keep
  have h := contains_observed Γ u hu
  refine Gaussian.unique_law (experiment Γ u hu).old h.linear h.rankClosed ?_ hx keep
  simpa only [Cubic.orbit,pow_zero,pow_one] using admissible (experiment Γ u hu) h.linear

theorem ordinary (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    ∃! μ, MarkedLaw (observed Γ u hu) (U u hu) (M u hu c) μ ∧
      (c ∈ visible Γ u hu ↔ μ = Measure.dirac 1) ∧
      (μ = 0 → Transcendental (visible Γ u hu) c) := by
  let _ := scalars Γ u hu
  obtain ⟨μ,h,uniq⟩ := marked u hu (M u hu c) ((experiment Γ u hu).ordinary.has c)
    ((experiment Γ u hu).keepC c)
  exact ⟨μ,⟨h,(visible_iff Γ u hu c).trans h.named,
    fun e => visible_transcendental Γ u hu (h.vectors.mpr e)⟩,fun _ a => uniq _ a.1⟩

#print axioms Gaussian.unique_law
#print axioms marked
#print axioms ordinary

end Seven
end Graviterra.Gaussian
end

end ScalarSevenLaw
