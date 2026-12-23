module

public import Mathlib.Algebra.Field.Subfield.Basic
public import TetraStereo.Gaussian.Part07
public import TetraStereo.Gaussian.Part10
public import TetraStereo.Gaussian.Part12
public import TetraStereo.Gaussian.Part13

@[expose] public section

section ScalarCorners

/-!
# Graviterra — recovering the commutant from involutions

Two opposite square-zero operators whose two products sum to one
provide the four matrix corners. In this situation every element
commuting with all involutions commutes with the entire subring.
Moreover every normalized reduced subring is fixed pointwise.
-/

namespace Graviterra.Normalizer
variable {R : Type*} [Ring R] {E D : Subring R} {u v a : R}

structure Pair (E : Subring R) (u v : R) : Prop where
  up : u ∈ E
  down : v ∈ E
  upzero : u*u = 0
  downzero : v*v = 0
  total : u*v + v*u = 1

variable (p : Pair E u v)
include p

lemma Pair.flip : Pair E v u :=
  ⟨p.down,p.up,p.downzero,p.upzero,(add_comm _ _).trans p.total⟩

lemma Pair.right : u*(u*v) = 0 := by rw [← mul_assoc,p.upzero,zero_mul]

lemma Pair.left : u*v*u = u := by
  have h := congrArg (u * ·) p.total

  rw [mul_add,p.right,zero_add,mul_one,← mul_assoc] at h
  exact h

lemma Pair.cross : Cross E (u*v) u :=
  ⟨E.mul_mem p.up p.down,p.up,by rw [← mul_assoc,p.left],p.left,p.right⟩

lemma Pair.inject {z : R} (hz : z ∈ E) (he : z*(u*v) = 0) {t : R} (ht : t ∈ E) :
    Cross E (u*v) (u*v*t*z) where
  diag := p.cross.diag
  elem := E.mul_mem (E.mul_mem p.cross.diag ht) hz
  proj := p.cross.proj
  out := by rw [← mul_assoc,← mul_assoc,p.cross.proj]
  back := by rw [mul_assoc,he,mul_zero]

def CommutesAcross (E : Subring R) (a : R) := ∀ {e n : R}, Cross E e n → Commute a n

theorem Pair.row (c : CommutesAcross E a) {t : R} (ht : t ∈ E) :
    Commute a (u*v*t) := by
  have h₁ := (c (p.inject p.up p.right ht)).mul_right (c p.flip.cross)
  have h₂ := c (p.inject p.flip.cross.diag (show v*u*(u*v) = 0 by
    rw [mul_assoc,p.right,mul_zero]) ht)
  have h := h₁.add_right h₂
  rw [mul_assoc (u*v*t),← mul_add,p.total,mul_one] at h
  exact h

theorem Pair.all (c : CommutesAcross E a) {t : R} (ht : t ∈ E) :
    Commute a t := by
  have h := (p.row c ht).add_right (p.flip.row c ht)
  rw [← add_mul,p.total,one_mul] at h
  exact h

theorem Pair.central_iff :
    (∀ g ∈ E, g*g = 1 → Commute a g) ↔ ∀ t ∈ E, Commute a t := by
  refine ⟨fun h _ ht => p.all (fun {_ _} n => n.central h) ht,fun h g hg _ => h g hg⟩

theorem Pair.normal_iff (t : NoTwo R) (d : Reduced D) :
    Stable E D ↔ ∀ a ∈ D, ∀ z ∈ E, Commute a z := by
  constructor
  · intro h a ha z hz
    exact p.all (fun {_ _} n => n.commutes t d h ha) hz
  intro h g hg e x hx
  rw [← (h _ hx _ hg).eq,mul_assoc,e,mul_one]
  exact hx

#print axioms Pair.all
#print axioms Pair.central_iff
#print axioms Pair.normal_iff

end Graviterra.Normalizer

end ScalarCorners

section ScalarRaw

/-!
# Graviterra — raw cuts and rank completion

For an arbitrary collection of unary arithmetic predicates, possibly
uncountable, define the rational diagram it generates and the rank closure.
Preserving the raw tests by inclusion is equivalent to preserving the
entire finite diagram. Its commutant is the graph part of the intersection
closure. The commutant for the rank completion is the graph part of the
completion itself.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Function Set Hat ScalarTerms ScalarTable
variable {S : Hat.System} [Module ℚ (Space S)]
  {I : Type} [Fintype I] {P : Set (I → Space S)}

structure Raw (S : Hat.System) where
  tests : Set (Set (Unit → Space S))
  valid : ∀ Q ∈ tests, Named Q

namespace Raw
variable (R : Raw S)

def carries (D : Old (Space S)) : Prop :=
  ∀ Q ∈ R.tests, D.has Q

def finite : Old (Space S) where
  has := fun P => ∀ D : Old (Space S), WithLinear D ℚ → R.carries D → D.has P
  full := fun D _ _ => D.full
  cap := fun hp hq D h t => D.cap (hp D h t) (hq D h t)
  sub := by intro I J _ _ f P hp D h t; exact D.sub f (hp D h t)
  drop := fun hp D h t => D.drop (hp D h t)
  diag := fun D _ _ => D.diag

theorem into : R.carries R.finite := fun Q h _ _ t => t Q h

theorem lin : WithLinear R.finite ℚ :=
  ⟨fun a _ h _ => h.scalar a,fun _ h _ => h.sum⟩

theorem inc : InAmbient (ambient S) R.finite := fun {_} [_] {_} h =>
  h (table S) (Hat.linear S) R.valid

def completed := ScalarClosed.closure (ranks S) R.inc

theorem inside : InAmbient (ambient S) R.completed :=
  ScalarClosed.inside (ranks S) R.inc

theorem linear : WithLinear R.completed ℚ :=
  ScalarClosed.linear (ranks S) R.inc ℚ R.lin

theorem closed : ScalarGenerated.Closed (ambient S) R.completed :=
  fun {_} [_] {_} => ScalarClosed.closed _ _

theorem seen : R.carries R.completed :=
  fun Q h => ScalarClosed.into _ _ (R.into Q h)

theorem minimal {D : Old (Space S)} (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (t : R.carries D)
    (hp : R.completed.has P) : D.has P := by
  apply cl hp.1
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.2 ε hε
  exact ⟨Q,hq D l t,d⟩

def keeps (T : Module.End ℚ (Space S)) : Prop :=
  ∀ Q ∈ R.tests, ∀ v ∈ Q, T ∘ v ∈ Q

theorem preserves (T : Module.End ℚ (Space S)) : R.keeps T ↔ EndPreserves R.finite T := by
  refine ⟨?_,fun h Q hq => h (R.into Q hq)⟩
  intro ht K _ Q hq
  have l : WithLinear (ScalarClosed.invariant T.toAddMonoidHom) ℚ := by
    constructor
    · intro a v h
      exact (map_smul T a (v false)).symm.trans (congrArg T h)
    intro v h
    exact (map_add T _ _).symm.trans (congrArg T h)
  exact hq _ l ht

theorem arithmetic_preserves (T : Module.End ℚ (Space S)) (ht : Named (ScalarTerms.graph T)) :
    R.keeps T ↔ EndPreserves R.completed T :=
  ⟨fun h => ScalarClosed.keeps (ranks S) R.inc (X := T.toAddMonoidHom) ht
    ((R.preserves T).mp h),fun h Q hq => h (R.seen Q hq)⟩
theorem raw_commutant (Y : Space S → Space S) :
    (∀ T : Module.End ℚ (Space S), R.keeps T → ∀ x, T (Y x) = Y (T x)) ↔
      ScalarTerms.graph Y = meetsOf R.finite (ScalarTerms.graph Y) := by
  simp only [R.preserves]
  exact restricted_commutant R.inc R.lin Y

theorem completed_commutant (Y : Space S → Space S) :
    CommutesWith R.completed ℚ Y ↔ R.completed.has (ScalarTerms.graph Y) :=
  commutant R.inside R.closed R.linear Y

theorem raw_invariant (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), R.keeps T → ∀ x ∈ P, T ∘ x ∈ P) ↔
      P = meetsOf R.finite P := by
  simp only [R.preserves]
  exact restricted_invariant R.inc R.lin hp

theorem completed_invariant (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), EndPreserves R.completed T → ∀ x ∈ P, T ∘ x ∈ P) ↔
      R.completed.has P :=
  invariant R.inside R.closed R.linear hp

theorem raw_orbit (x y : I → Space S) :
    y ∈ hull R.finite x ↔
      ∃ T : Module.End ℚ (Space S), R.keeps T ∧ T ∘ x = y := by
  simp only [R.preserves]
  exact end_orbit _ R.finite R.inc R.lin x y

theorem completed_orbit (x y : I → Space S) :
    y ∈ hull R.completed x ↔
      ∃ T : Module.End ℚ (Space S), EndPreserves R.completed T ∧ T ∘ x = y :=
  end_orbit _ R.completed R.inside R.linear x y

#print axioms minimal
#print axioms preserves
#print axioms arithmetic_preserves
#print axioms raw_commutant
#print axioms completed_commutant
#print axioms raw_invariant
#print axioms completed_invariant
#print axioms raw_orbit
#print axioms completed_orbit

end Raw
end Graviterra.Reconstruction
end

end ScalarRaw

section ScalarInvolutive

/-!
# Graviterra — involutions recover the graph algebra on the arithmetic space

Self-doubling of the full table supplies the two opposite square-zero
maps for every subdiagram at once. We characterize the reduced subrings
normalized by the involutions. Their operators need not be preservers.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Set Function Hat ScalarTerms Normalizer
variable {S : Hat.System} [Module ℚ (Space S)]
  {D : Old (Space S)} (inc : InAmbient (ambient S) D)

abbrev End (S : Hat.System) [Module ℚ (Space S)] := Module.End ℚ (Space S)

include inc

def endRing (inc : InAmbient (ambient S) D) : Subring (End S) where
  carrier := {T | EndPreserves D T}
  zero_mem' := fun {_} [_] {_} hp _ _ => (ambient S).zero (inc hp)
  one_mem' := fun {_} [_] {_} _ _ hx => hx
  mul_mem' := fun {_ _} hf hg {_} [_] {_} hp x hx => hf hp _ (hg hp x hx)
  add_mem' := by
    intro f g hf hg K _ P hp x hx
    have H := inc hp
    have h := (ambient S).diff H (hf hp x hx)
      ((ambient S).diff H ((ambient S).zero H) (hg hp x hx))
    rw [zero_sub,sub_neg_eq_add] at h
    exact h
  neg_mem' := by
    intro f hf K _ P hp x hx
    have H := inc hp
    have h := (ambient S).diff H ((ambient S).zero H) (hf hp x hx)
    rw [zero_sub] at h
    exact h

omit inc in
def pass (e : Space S ≃ₗ[ℚ] Space S × Space S) (b : Bool) : End S where
  toFun x := e.symm (if b then (0,(e x).1) else ((e x).2,0))
  map_add' x y := by
    cases b <;> simp [map_add e,← map_add e.symm,Prod.mk_add_mk]
  map_smul' k x := by
    cases b <;> simp [map_smul e,← map_smul e.symm,Prod.smul_mk] <;>
      exact (smul_zero (A := Space S) k).symm

theorem doubling : ∃ u v : End S, Pair (endRing inc) u v := by
  obtain ⟨e,h⟩ := Hat.double S
  have keeps (b : Bool) : pass e b ∈ endRing inc := by
    intro K _ P hp x hx
    have h₁ := h (inc hp)
    have h₂ := (h₁ _).mp hx
    apply (h₁ _).mpr
    have h₀ := (ambient S).zero (inc hp)
    cases b
    · have he : e ∘ (pass e false ∘ x) = fun i => ((e (x i)).2,0) :=
        funext fun _ => e.apply_symm_apply _
      rw [he]
      exact ⟨h₂.2,h₀⟩
    have he : e ∘ (pass e true ∘ x) = fun i => (0,(e (x i)).1) :=
      funext fun _ => e.apply_symm_apply _
    rw [he]
    exact ⟨h₀,h₂.1⟩
  refine ⟨_,_,keeps false,keeps true,?_,?_,?_⟩
  · apply LinearMap.ext
    intro x
    apply e.injective
    simp [pass]
  · apply LinearMap.ext
    intro x
    apply e.injective
    simp [pass]
  apply LinearMap.ext
  intro x
  apply e.injective
  simp [pass,Prod.mk_add_mk]

omit inc in
theorem no_two (S : Hat.System) [Module ℚ (Space S)] : NoTwo (End S) := by
  intro X h
  apply LinearMap.ext
  intro x
  have hz : X x + X x = 0 := DFunLike.congr_fun h x
  rw [← two_smul (R := ℚ)] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
theorem centralizer (Y : End S) :
    (∀ g ∈ endRing inc, g*g = 1 → Commute Y g) ↔ CommutesWith D ℚ Y := by
  obtain ⟨_,_,h⟩ := doubling inc
  rw [h.central_iff]
  exact ⟨fun hh T he x => (DFunLike.congr_fun (hh T he).eq x).symm,
    fun hh T he => LinearMap.ext fun x => (hh T he x).symm⟩

theorem normalized {A : Subring (End S)} (h : Reduced A) :
    Stable (endRing inc) A ↔ ∀ Y ∈ A, CommutesWith D ℚ Y := by
  obtain ⟨_,_,p⟩ := doubling inc
  rw [p.normal_iff (no_two S) h]
  exact ⟨fun hh Y hy T ht x => (DFunLike.congr_fun (hh Y hy T ht).eq x).symm,
    fun hh Y hy T ht => LinearMap.ext fun x => (hh Y hy T ht x).symm⟩

theorem normalized_fixed {A : Subring (End S)} (h : Reduced A) (st : Stable (endRing inc) A)
    (Y : End S) (hy : Y ∈ A) (g : End S) (hg : g ∈ endRing inc) (e : g*g = 1) :
    g * Y * g = Y := by
  have c := (centralizer inc Y).mpr ((normalized inc h).mp st Y hy) g hg e
  rw [← c.eq,mul_assoc,e,mul_one]

variable (lin : WithLinear D ℚ) (cl : ScalarGenerated.Closed (ambient S) D)
include lin cl

theorem fixed_iff (Y : End S) :
    (∀ g ∈ endRing inc, g*g = 1 → Commute Y g) ↔ D.has (ScalarTerms.graph Y) :=
  (centralizer inc Y).trans (commutant inc cl lin Y)

theorem normalized_iff {A : Subring (End S)} (h : Reduced A) :
    Stable (endRing inc) A ↔ ∀ Y ∈ A, D.has (ScalarTerms.graph Y) := by
  rw [normalized inc h]
  simp only [commutant inc cl lin]

#print axioms doubling
#print axioms centralizer
#print axioms normalized
#print axioms normalized_fixed
#print axioms fixed_iff
#print axioms normalized_iff

end Graviterra.Reconstruction
end

end ScalarInvolutive

section ScalarCoefficients

/-!
# Graviterra — the intrinsic constants relative to an acting field

For any field acting by additive endomorphisms, take the elements
commuting with all old preservers. These form a subfield. For a closed
diagram they are exactly the elements whose graphs are observations.
For raw cuts they are detected by intersections of finite constructions.
Both tests can be restricted to involutions.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Function Hat ScalarTerms
variable {S : Hat.System} [Module ℚ (Space S)] {K : Type} [Field K]
  (B : K →+* AddMonoid.End (Space S)) (D : Old (Space S))

def coefficients : Subfield K where
  carrier := {a | CommutesWith D ℚ (B a)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq,map_zero]
    exact fun T _ _ => T.map_zero
  one_mem' := by
    rw [Set.mem_ofPred_eq,map_one]
    exact fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq,map_add]
    intro T ht x
    exact (map_add T _ _).trans (congrArg₂ (· + ·) (ha T ht x) (hb T ht x))
  neg_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq,map_neg]
    intro T ht x
    exact (map_neg T _).trans (congrArg Neg.neg (ha T ht x))
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq,map_mul]
    intro T ht x
    exact (ha T ht _).trans (congrArg (B a) (hb T ht x))
  inv_mem' := by
    intro a ha
    by_cases hz : a = 0
    · rwa [hz,inv_zero,← hz]
    have e (x) : B a⁻¹ (B a x) = x := by
      change (B a⁻¹ * B a) x = x
      rw [← map_mul,inv_mul_cancel₀ hz,map_one]
      rfl
    have f (x) : B a (B a⁻¹ x) = x := by
      change (B a * B a⁻¹) x = x
      rw [← map_mul,mul_inv_cancel₀ hz,map_one]
      rfl
    intro T ht x
    apply (show LeftInverse (B a⁻¹) (B a) from e).injective
    rw [← ha T ht,f,f]

def asLinear (T : AddMonoid.End (Space S)) : End S where
  toFun := T
  map_add' := map_add T
  map_smul' := map_rat_smul T

variable {D} (inc : InAmbient (ambient S) D)

include inc in
theorem coefficient_fixed (a : K) :
    a ∈ coefficients B D ↔
      ∀ g ∈ endRing inc, g*g = 1 → Commute (asLinear (B a)) g :=
  (centralizer inc (asLinear (B a))).symm

include inc in
theorem coefficient_graph (lin : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (a : K) :
    a ∈ coefficients B D ↔ D.has (ScalarTerms.graph (B a)) :=
  commutant inc cl lin _

variable (R : Raw S)

theorem coefficient_raw (a : K) :
    a ∈ coefficients B R.finite ↔
      ScalarTerms.graph (B a) = meetsOf R.finite (ScalarTerms.graph (B a)) :=
  restricted_commutant R.inc R.lin _

theorem coefficient_completed (a : K) :
    a ∈ coefficients B R.completed ↔ R.completed.has (ScalarTerms.graph (B a)) :=
  R.completed_commutant _

theorem coefficient_le : coefficients B R.finite ≤ coefficients B R.completed := by
  intro a h T ht
  exact h T (fun {_} [_] {_} hp => ht (ScalarClosed.into _ _ hp))

#print axioms coefficients
#print axioms coefficient_fixed
#print axioms coefficient_graph
#print axioms coefficient_raw
#print axioms coefficient_completed
#print axioms coefficient_le

end Graviterra.Reconstruction
end

end ScalarCoefficients

section ScalarLocalInverse

/-!
# Graviterra — a locally predictable unit has predictable inverse

The two projections of the old orbit of (v,Xv) have identical images.
Rank-nullity then gives equal ranks to the two preimages of an old Z.
Their inclusion is consequently reversible.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable ScalarChain Reconstruction
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {X Y : Space S →+ Space S} {P : Set (I → Space S)}

theorem restricted_rank (i : J → I) (hp : (ambient S).alg.has P)
    (hz : (ambient S).alg.has Z) :
    rank (restrictInput P i Z) =
      rank ((select i '' P) ∩ Z) + (rank P - rank (select i '' P)) := by
  have hn := nullity (ranks S) (select_has (ambient S).alg i) (restrict_has i hp hz)
  have he : select i '' restrictInput P i Z = select i '' P ∩ Z := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hz'⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hz'⟩
    rintro ⟨⟨x,hx,rfl⟩,hz'⟩
    exact ⟨x,⟨hx,hz'⟩,rfl⟩
  have hk : part (select i) (restrictInput P i Z) = part (select i) P := by
    ext x
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    exact (show select i x ∈ Z by rw [h.2]; exact (ambient S).zero hz)
  rw [he,hk] at hn
  exact hn.trans (congrArg (_ + ·) (eq_sub_of_add_eq' (nullity (ranks S)
    (select_has (ambient S).alg i) hp).symm))

theorem reversible (i o : J → I) (hp : (ambient S).alg.has P)
    (hz : (ambient S).alg.has Z) (he : select i '' P = select o '' P)
    (inc : restrictInput P i Z ⊆ restrictInput P o Z) :
    restrictInput P o Z ⊆ restrictInput P i Z := by
  have heq : rank (restrictInput P i Z) = rank (restrictInput P o Z) := by
    rw [restricted_rank i hp hz,restricted_rank o hp hz,he]
  by_contra hn
  exact ((ranks S).strict (restrict_has i hp hz) (restrict_has o hp hz) inc
    (fun e => hn e.symm.subset)).ne heq

variable [Module ℚ (Space S)]

theorem comp_keeps {T : Module.End ℚ (Space S)} (ht : EndPreserves D T)
    (hy : Preserves D Y) : EndPreserves D (T.comp (asLinear Y)) :=
  fun {_} [_] {_} hp x hx => ht hp _ (hy hp x hx)

omit [Fintype J] in
theorem both_images (hx : Preserves D X) (hy : Preserves D Y) (e : LeftInverse Y X) :
    select Sum.inl '' relation D v X = select Sum.inr '' relation D v X := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨T,ht,rfl⟩,rfl⟩
    refine ⟨_,⟨_,comp_keeps ht hy,rfl⟩,funext fun j => ?_⟩
    exact congrArg T (e (v j))
  rintro _ ⟨_,⟨T,ht,rfl⟩,rfl⟩
  exact ⟨_,⟨_,comp_keeps ht hx,rfl⟩,rfl⟩

theorem Predicts.inverse (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hz : D.has Z)
    (hx : Preserves D X) (hy : Preserves D Y) (e : LeftInverse Y X)
    (h : Predicts D Z v X) : Predicts D Z v Y := by
  intro T ht hv
  let F := T.comp (asLinear Y)
  have hh : EndPreserves D F := comp_keeps ht hy
  have he : F ∘ (X ∘ v) = T ∘ v := funext fun j => congrArg T (e (v j))
  have he' := reversible Sum.inl Sum.inr (hd (relation_old hd l cl v X)) (hd hz)
    (both_images hx hy e) h.deterministic
  have hh' : F ∘ (X ∘ v) ∈ Z := he.symm ▸ hv
  exact (he' ⟨⟨F,hh,rfl⟩,hh'⟩).2

#print axioms restricted_rank
#print axioms reversible
#print axioms both_images
#print axioms Predicts.inverse

end Graviterra.ScalarLocal
end

end ScalarLocalInverse

section ScalarColumnRelation

/-!
# Graviterra — realizing an arbitrary pencil on its reachable quotient

Saturate the input-output relation by Z on both sides. If every element
of Z is the residual of a witness with input in Z, then every solution
modulo Z can be corrected to an exact one. This is the step that retains
the full quantitative information in a comparison with a generic action.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)} {Z : Set (J → Space S)}
  (i o : J → I)

def saturation (P : Set (I → Space S)) (Z : Set (J → Space S)) :=
  plus (select (Sum.elim i o) '' P) (rect Z Z)

theorem saturation_old [Module ℚ (Space S)] (l : WithLinear D ℚ) (hp : D.has P) (hz : D.has Z) :
    D.has (saturation i o P Z) :=
  ScalarMatrixRules.sum l (ScalarMatrixRules.map_image (select_has D _) hp)
    (D.cap (D.pull Sum.inl hz) (D.pull Sum.inr hz))

omit [Fintype I] in
theorem saturated_start (hz : (ambient S).alg.has Z) :
    start (saturation i o P Z) = plus (select i '' P) Z := by
  unfold start saturation
  rw [plus_image,image_image]
  have e : select Sum.inl '' rect Z Z = Z := by
    exact Subset.antisymm (image_subset_iff.mpr (fun _ h => h.1))
      (fun x hx => ⟨Sum.elim x 0,⟨hx,(ambient S).zero hz⟩,rfl⟩)
  rw [e]
  rfl

omit [Fintype I] in
theorem saturated_vertical (hz : (ambient S).alg.has Z)
    (det : ∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) :
    VerticalIn (saturation i o P Z) Z := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩ e
  have input : select i x ∈ Z := by
    have h : select i x + y ∘ Sum.inl = 0 := e
    have h' : select i x + y ∘ Sum.inl ∈ Z := h.symm ▸ (ambient S).zero hz
    simpa only [add_sub_cancel_right] using (ambient S).diff hz h' hy.1
  show select o x + y ∘ Sum.inr ∈ Z
  simpa only [zero_sub,sub_neg_eq_add] using (ambient S).diff hz
    (det x hx input) ((ambient S).diff hz ((ambient S).zero hz) hy.2)

theorem saturated_agreement (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Z)
    (stable : ∀ x ∈ Z, X ∘ x ∈ Z)
    (onto : residual i o X '' restrictInput P i Z = Z) :
    agreement (saturation i o P Z) X =
      plus (select i '' part (residual i o X) P) Z := by
  apply Subset.antisymm
  · rintro x ⟨_,⟨⟨_,⟨u,hu,rfl⟩,w,hw,rfl⟩,eq⟩,rfl⟩
    have h : residual i o X u = X ∘ (w ∘ Sum.inl) - w ∘ Sum.inr := by
      funext j
      have a : u (o j) + w (.inr j) = X (u (i j) + w (.inl j)) :=
        (res_zero _ _ _ _).mp eq j
      rw [map_add] at a
      change u (o j) - X (u (i j)) = X (w (.inl j)) - w (.inr j)
      exact sub_eq_sub_iff_add_eq_add.mpr (a.trans (add_comm _ _))
    have hZ : residual i o X u ∈ Z := h.symm ▸ (ambient S).diff hz (stable _ hw.1) hw.2
    obtain ⟨v,hv,he⟩ := onto.symm.subset hZ
    have hzero : residual i o X (u-v) = 0 := by rw [map_sub,he,sub_self]
    have hin : select i v + w ∘ Sum.inl ∈ Z := by
      simpa only [zero_sub,sub_neg_eq_add] using (ambient S).diff hz hv.2
        ((ambient S).diff hz ((ambient S).zero hz) hw.1)
    refine ⟨_,⟨u-v,⟨(ambient S).diff hp hu hv.1,hzero⟩,rfl⟩,_,hin,?_⟩
    change select i (u-v) + (select i v + w ∘ Sum.inl) = select i u + w ∘ Sum.inl
    rw [map_sub,← add_assoc,sub_add_cancel]
  rintro _ ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩
  let f := select (V := Space S) (Sum.elim i o)
  let z := Sum.elim y (X ∘ y)
  have mem : f x + z ∈ saturation i o P Z :=
    ⟨_,⟨x,hx.1,rfl⟩,z,⟨hy,stable y hy⟩,rfl⟩
  refine ⟨_,⟨mem,(res_zero _ _ _ _).mpr ?_⟩,rfl⟩
  intro j
  change x (o j) + X (y j) = X (x (i j) + y j)
  rw [map_add,(res_zero _ _ _ _).mp hx.2 j]

#print axioms saturation_old
#print axioms saturated_start
#print axioms saturated_vertical
#print axioms saturated_agreement

end Graviterra.ScalarIteration
end

end ScalarColumnRelation

section ScalarColumnExcess

/-!
# Graviterra — the exact excess is an agreement rank in an old quotient

Subtracting the generic kernel rank leaves the rank of the agreement
inputs outside the zero class. The quotient depends on the old equation
alone. Its domain rank is bounded by the original projected input rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)} {Z : Set (J → Space S)}
  (i o : J → I)

theorem rank_saturated (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Z) :
    rank (plus (select i '' P) Z) - rank Z = rank P - rank (restrictInput P i Z) := by
  have m : rank (plus (select i '' P) Z) + rank (select i '' P ∩ Z) =
      rank (select i '' P) + rank Z :=
    modular (ranks S) (image_has (select_has (ambient S).alg i) hp) hz
  linarith only [m,ScalarLocal.restricted_rank i hp hz]

theorem domain_budget (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Z) :
    rank (start (saturation i o P Z)) - rank Z ≤ rank (select i '' P) := by
  rw [saturated_start i o hz]
  have h := image_has (select_has (ambient S).alg i) hp
  have le : 0 ≤ rank (select i '' P ∩ Z) := nonneg (ranks S) ((ambient S).alg.cap h hz)
  have m : rank (plus (select i '' P) Z) + rank (select i '' P ∩ Z) =
      rank (select i '' P) + rank Z := modular (ranks S) h hz
  linarith only [le,m]

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
include hd l cl hu

theorem quotient_formula (hp : D.has P) :
    ∃ Z : Set (J → Space S), D.has Z ∧ D.has (saturation i o P Z) ∧
      VerticalIn (saturation i o P Z) Z ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) → Preserves D X →
        Z ⊆ agreement (saturation i o P Z) X ∧
        rank (part (residual i o X) P) - rank (part (residual i o U) P) =
          rank (agreement (saturation i o P Z) X) - rank Z := by
  obtain ⟨Z,hz,det,onto⟩ := canonical i o hd cl hp
  refine ⟨_,hz,saturation_old i o l hp hz,saturated_vertical i o (hd hz) det,?_⟩
  intro X hx keep
  rw [saturated_agreement i o (hd hp) (hd hz) (keep hz) (onto X hx keep)]
  have kx := part_has (graph_residual i o hx) (hd hp)
  refine ⟨fun z h => ⟨0,⟨0,(ambient S).zero kx,(select i).map_zero⟩,z,h,zero_add _⟩,?_⟩
  rw [rank_saturated i kx (hd hz)]
  have E : part (residual i o U) (restrictInput P i Z) = part (residual i o U) P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu.avoids hp hz i o det v h.1 ?_⟩,h.2⟩⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have F : part (residual i o X) (restrictInput P i Z) =
      restrictInput (part (residual i o X) P) i Z := by
    ext v
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have hw := hd (restrict_has i hp hz)
  have x := nullity (ranks S) (graph_residual i o hx) hw
  have u := nullity (ranks S) (graph_residual i o hu.graph) hw
  rw [F,onto X hx keep] at x
  rw [E,onto U hu.graph hu.keep] at u
  exact congrArg (_ - ·) (add_left_cancel (u.symm.trans x))

#print axioms rank_saturated
#print axioms domain_budget
#print axioms quotient_formula

end Graviterra.ScalarIteration
end

end ScalarColumnExcess

section ScalarColumnScores

/-!
# Graviterra — a length-m column test bounds every score error by input rank / m

Kernels can only gain rank compared with the generic action. Projection
subtracts two such gains on nested domains, so the absolute error of the
observed response uses the same single budget.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S} {n : ℕ}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
  (i o : J → I) (k : K → I)

theorem projected (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    rank (part (residual i o X) P) = score (ranked S) P i o k X +
      rank (part (residual i o X) (part (select k) P)) := by
  have e : part (select k) (part (residual i o X) P) =
      part (residual i o X) (part (select k) P) := by ext; exact and_right_comm
  have h := nullity (ranks S) (select_has (ambient S).alg k)
    (part_has (graph_residual i o hx) hp)
  rw [e] at h
  exact h

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (den : Density D X n)
include hd l cl hu hx keep den

theorem kernel_budget (hp : D.has P) :
    0 ≤ rank (part (residual i o X) P) - rank (part (residual i o U) P) ∧
    ((n : ℝ)+1) * (rank (part (residual i o X) P) - rank (part (residual i o U) P)) ≤
      rank (select i '' P) := by
  obtain ⟨Z,hz,hr,det,f⟩ := quotient_formula i o hd l cl hu hp
  obtain ⟨sub,eq⟩ := f X hx keep
  rw [eq]
  refine ⟨sub_nonneg.mpr (mono (ranks S) (hd hz) (agreement_has (hd hr) hx) sub),?_⟩
  exact le_trans (by linarith only [finite_bound hd hr hz det hx keep den])
    (domain_budget i o (hd hp) (hd hz))

theorem budget (hp : D.has P) : ((n : ℝ)+1) *
    |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤ rank (select i '' P) := by
  have hq : D.has (part (select k) P) :=
    D.cap hp (ScalarMatrixRules.map_preimage (select_has D k) (bot_has D))
  obtain ⟨a,b⟩ := kernel_budget i o hd l cl hu hx keep den hp
  obtain ⟨c,d⟩ := kernel_budget i o hd l cl hu hx keep den hq
  rw [projected i o k (hd hp) hx,projected i o k (hd hp) hu.graph] at a b
  have inc : rank (select i '' part (select k) P) ≤ rank (select i '' P) :=
    mono (ranks S) (image_has (select_has (ambient S).alg _) (hd hq))
      (image_has (select_has (ambient S).alg _) (hd hp)) (image_mono (fun _ h => h.1))
  have pos : 0 ≤ (n : ℝ)+1 := by positivity
  have lo := mul_nonneg pos a
  have hi := mul_nonneg pos c
  rw [← abs_of_nonneg pos,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [lo,d,inc],by linarith only [b,hi]⟩

theorem score_bound (hp : D.has P) :
    |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) / ((n : ℝ)+1) := by
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)+1),mul_comm]
  exact budget i o k hd l cl hu hx keep den hp

#print axioms projected
#print axioms kernel_budget
#print axioms budget
#print axioms score_bound

end Graviterra.ScalarIteration
end

end ScalarColumnScores

section ScalarColumnPrediction

/-!
# Graviterra — a converse for finite prediction on old quotients

A relation may predict X on a quotient with an exceptional input
subspace. The finite-length test bounds this agreement. Conversely
one column giving defect a supplies one such relation whose excess
is at least a. The converse uses one avoiding reference action.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ}
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}

def excess (X : Space S →+ Space S) (n : ℕ)
    (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)) :=
  ((n:ℝ)+1) * (rank (agreement R X) - rank Z) - (rank (start R) - rank Z)

def Predictions (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    D.has R → D.has Z → VerticalIn R Z → excess X n R Z ≤ 0

theorem agreement_le (hd : InAmbient (ambient S) D) (hr : D.has R)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) (n : ℕ) :
    rank (agreement R X) ≤ rank (list X (paths R n)) := by
  have hl := labeled hx (hd (old hr n))
  have e : agreement R X ⊆ select first '' list X (paths R n) :=
    fun _ hv => ⟨_,travels hr keep hv n,rfl⟩
  have f := select_has (ambient S).alg (first (J := J) (n := n))
  have h : rank (agreement R X) ≤ rank (select first '' list X (paths R n)) :=
    mono (ranks S) (agreement_has (hd hr) hx) (image_has f hl) e
  exact h.trans ((le_add_of_nonneg_right (nonneg (ranks S) (part_has f hl))).trans_eq
    (nullity (ranks S) f hl).symm)

theorem of_vertical {I : Type} {P : Set (I → Space S)} (i o : J → I)
    (hz : (ambient S).alg.has Z) (det : VerticalIn (saturation i o P Z) Z) :
    ∀ v ∈ P, select i v ∈ Z → select o v ∈ Z := by
  intro v hv h
  let y : J ⊕ J → Space S := Sum.elim (0 - select i v) 0
  let w := select (Sum.elim i o) v + y
  have mem : w ∈ saturation i o P Z :=
    ⟨_,⟨v,hv,rfl⟩,y,⟨(ambient S).diff hz ((ambient S).zero hz) h,(ambient S).zero hz⟩,rfl⟩
  have e : w ∘ Sum.inl = 0 := by
    change select i v + (0 - select i v) = 0
    simp
  have a : select o v + 0 ∈ Z := det w mem e
  rwa [add_zero] at a

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (hu : Admissible D U)
include hd cl l hx keep

theorem excess_bound (hr : D.has R) (hz : D.has Z) (det : VerticalIn R Z) (n : ℕ) :
    excess X n R Z ≤ Fintype.card J * potential D X n := by
  apply le_trans _ (gain_bound hd hx cl l (old hr n))
  have a := mul_le_mul_of_nonneg_left (agreement_le hd hr hx keep n)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [excess,gain]
  linarith only [a,cost (hd hr) (hd hz) det n]

include hu
theorem detects {P : Set (Index n J → Space S)} (hp : D.has P) :
    ∃ (T : Set ((Fin n × J) ⊕ (Fin n × J) → Space S)) (Z : Set (Fin n × J → Space S)),
      D.has T ∧ D.has Z ∧ VerticalIn T Z ∧ gain X P ≤ excess X n T Z := by
  obtain ⟨Z,hz,ht,det,f⟩ := quotient_formula prev next hd l cl hu hp
  obtain ⟨_,e⟩ := f X hx keep
  refine ⟨_,_,ht,hz,det,?_⟩
  have eq : list U (restrictInput P prev Z) = list U P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu.avoids hp hz prev next
      (of_vertical prev next (hd hz) det) v h.1 ?_⟩,h.2⟩⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have d := (all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n (restrict_has prev hp hz)
  rw [eq] at d
  rw [excess,← e,saturated_start prev next (hd hz),rank_saturated prev (hd hp) (hd hz),gain]
  unfold list at *
  linarith only [d]

theorem predictions_iff : Density D X n ↔ Predictions D X n := by
  constructor
  · intro den J _ R Z hr hz det
    have e := excess_bound hd cl l hx keep hr hz det n
    rwa [(passing hd hx cl l).mp den,mul_zero] at e
  intro h J _ P hp
  obtain ⟨_,_,ht,hz,v,e⟩ := detects hd cl l hx keep hu hp
  exact sub_nonpos.mp (e.trans (h ht hz v))

theorem prediction_witness (n : ℕ) :
    ∃ (T : Set ((Fin n × Unit) ⊕ (Fin n × Unit) → Space S)) (Z : Set (Fin n × Unit → Space S)),
      D.has T ∧ D.has Z ∧ VerticalIn T Z ∧ potential D X n ≤ excess X n T Z := by
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
  rw [← e]
  exact detects hd cl l hx keep hu hp

#print axioms agreement_le
#print axioms of_vertical
#print axioms excess_bound
#print axioms detects
#print axioms predictions_iff
#print axioms prediction_witness

end Graviterra.ScalarIteration
end

end ScalarColumnPrediction

section ScalarColumnFraction

/-!
# Graviterra — interpolation between consecutive lengths

A fraction t of the last entry costs t times the rank of the last
fibre. The first m entries are charged in full. This interpolates
a test on trajectories of a fixed operator.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]
  {P : Set (Index (n+1) J → Space S)}
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}

def blend (t a b : ℝ) := (1-t)*a + t*b

theorem blend_le {t a b u v : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ u) (hb : b ≤ v) :
    blend t a b ≤ blend t u v := add_le_add
  (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb ht.1)

def charge (t : ℝ) (P : Set (Index (n+1) J → Space S)) :=
  blend t (rank (select prev '' P)) (rank P)

def profit (X : Space S →+ Space S) (t : ℝ) (P : Set (Index (n+1) J → Space S)) :=
  ((n:ℝ)+1+t) * rank (list X P) - charge t P

def valueAt (X : Space S →+ Space S) (q : ℝ) (R : Set (J ⊕ J → Space S))
    (Z : Set (J → Space S)) :=
  q * (rank (agreement R X) - rank Z) - (rank (start R) - rank Z)

def Affordable (D : Old (Space S)) (X : Space S →+ Space S) (q : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    D.has R → D.has Z → VerticalIn R Z → valueAt X q R Z ≤ 0

def Fractional (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) (t : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {P : Set (Index (n+1) J → Space S)}, D.has P → profit X t P ≤ 0

theorem charge_eq (t : ℝ) (hp : (ambient S).alg.has P) :
    charge t P = rank (select prev '' P) + t * rank (fibre P) := by
  have e : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  rw [charge,blend,e]
  ring

omit [Fintype J] in
theorem profit_eq (t : ℝ) :
    profit X t P = blend t (((n:ℝ)+1) * rank (list X P) - rank (select prev '' P)) (gain X P) := by
  rw [profit,charge,gain,Nat.cast_succ,blend,blend]
  ring

theorem charge_paths (hr : (ambient S).alg.has R)
    (hz : (ambient S).alg.has Z) (det : VerticalIn R Z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    charge t (paths R (n+1)) ≤ rank (start R) + ((n:ℝ)+t)*rank Z := by
  have sel := select_has (ambient S).alg (prev (J := J) (n := n+1))
  have b : rank (select prev '' paths R (n+1)) ≤ rank (paths R n) :=
    mono (ranks S) (image_has sel (old hr (n+1))) (old hr n)
      (image_subset_iff.mpr fun _ h => h.1)
  apply le_trans (blend_le ht (b.trans (cost hr hz det n)) (cost hr hz det (n+1)))
  rw [blend,Nat.cast_succ]
  exact le_of_eq (by ring)

theorem predict_paths (hd : InAmbient (ambient S) D) (hr : D.has R) (hz : D.has Z)
    (det : VerticalIn R Z) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    valueAt X ((n:ℝ)+1+t) R Z ≤ profit X t (paths R (n+1)) := by
  have e := mul_le_mul_of_nonneg_left (agreement_le hd hr hx keep (n+1))
    (add_nonneg (by positivity : 0 ≤ (n:ℝ)+1) ht.1)
  rw [valueAt,profit]
  linarith only [e,charge_paths (hd hr) (hd hz) det ht n]

theorem fraction_charge {Y : Set (Fin (n+1) × J → Space S)}
    (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Y) (t : ℝ) :
    charge t P - charge t (restrictInput P prev Y) = rank P - rank (restrictInput P prev Y) := by
  have hw := restrict_has prev hp hz
  have e : fibre (restrictInput P prev Y) = fibre P := by
    ext v
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [mem_preimage,h.2]; exact (ambient S).zero hz⟩,h.2⟩⟩
  have a : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  have b : rank (restrictInput P prev Y) = rank (select prev '' restrictInput P prev Y) +
      rank (fibre (restrictInput P prev Y)) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hw
  rw [charge_eq t hp,charge_eq t hw,a,b,e]
  ring

theorem profit_upper (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    profit X t P ≤ blend t (gain X (select prev '' P)) (gain X P) := by
  rw [profit_eq]
  exact blend_le ht (sub_le_sub (mul_le_mul_of_nonneg_left (prefix_rank hx hp)
    (by positivity : 0 ≤ (n:ℝ)+1)) le_rfl) le_rfl

#print axioms charge_eq
#print axioms profit_eq
#print axioms predict_paths
#print axioms fraction_charge
#print axioms profit_upper

end Graviterra.ScalarIteration
end

end ScalarColumnFraction

section ScalarRealEnvelope

/-!
# Graviterra — exact agreement with the fractional experiment

Every supporting line lies below the profit of an old history at
the specified length. Conversely, for any old relation its true
starting points supply a line above its profit.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K : Set (Unit → Space S)} {n : ℕ} {t : ℝ} {P : Set (Index (n+1) Unit → Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (ht : t ∈ Icc (0:ℝ) 1)

theorem zero_test {J : Type} [Fintype J] :
    profit X t ({0} : Set (Index (n+1) J → Space S)) = 0 := by
  have e : list X ({0} : Set (Index (n+1) J → Space S)) = {0} :=
    Subset.antisymm (fun _ h => h.1)
      (singleton_subset_iff.mpr ⟨rfl,(residual prev next X).map_zero⟩)
  rw [profit,e,charge,image_singleton,AddMonoidHom.map_zero]
  have a {J : Type} [Fintype J] : rank ({0} : Set (J → Space S)) = 0 := (ranks S).empty
  simp only [blend,a,mul_zero,add_zero,sub_zero]

include hd cl

theorem value (K : Set (Unit → Space S)) (n : ℕ) (t : ℝ) :
    line D X K n ((n:ℝ)+1+t) =
      ((n:ℝ)+1+t)*rank K - charge t (envelope D X K (n+1)) := by
  rw [line,charge_eq t (hd (old hd cl _ _ _)),truncate hd cl,add_sub_cancel_left]
  rfl

include hx keep ht

theorem under_test (hk : (ambient S).alg.has K) (n j : ℕ) :
    line D X K j ((n:ℝ)+1+t) ≤ profit X t (envelope D X K (n+1)) := by
  have a := upper (K := K) hd cl keep j n
  have b := upper (K := K) hd cl keep j (n+1)
  rw [Nat.cast_succ] at b
  have c := blend_le ht a b
  have d : charge t (envelope D X K (n+1)) ≤
      cost D X K j + (((n:ℝ)+1+t)-((j:ℝ)+1))*marginal D X K (j+1) := by
    rw [charge,truncate hd cl]
    refine c.trans_eq ?_
    rw [blend]
    ring
  rw [line,profit]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (rank_supported hx hk
    (hd (old hd cl K X _)) (fun _ h => contains h)) (add_nonneg (by positivity) ht.1)) d

theorem test_le (hp : D.has P) :
    profit X t P ≤ curve D X ((n:ℝ)+1+t) := by
  let K := select first '' list X P
  have f := select_has (ambient S).alg (first (n := n+1) (J := Unit))
  have hk := image_has f (labeled hx (hd hp))
  have e : rank (list X P) = rank K := by
    apply select_rank (ranks S) (labeled hx (hd hp))
    intro v hv h
    rw [← as_column hv,h]
    funext p
    exact iterate_fixed X.map_zero _
  have inc : envelope D X K (n+1) ⊆ P := by
    apply minimal hp
    rintro _ ⟨v,hv,rfl⟩
    rw [as_column hv]
    exact hv.1
  have a : 1 ≤ (n:ℝ)+1+t := by linarith only [Nat.cast_nonneg (α := ℝ) n,ht.1]
  apply le_trans _ (minorant hd cl keep hk n a)
  rw [value hd cl,profit,e]
  have p := hd (old hd cl K X (n+1))
  have g := select_has (ambient S).alg (prev (J := Unit) (n := n+1))
  exact sub_le_sub le_rfl (blend_le ht (mono (ranks S) (image_has g p)
    (image_has g (hd hp)) (image_mono inc)) (mono (ranks S) p (hd hp) inc))

theorem upper_iff {a : ℝ} :
    curve D X ((n:ℝ)+1+t) ≤ a ↔
    ∀ P : Set (Index (n+1) Unit → Space S), D.has P → profit X t P ≤ a := by
  refine ⟨fun h _ hp => (test_le hd cl hx keep ht hp).trans h,fun h => below ?_⟩
  rintro _ (rfl|⟨K,j,hk,_,rfl⟩)
  · exact zero_test.symm.trans_le (h _ (bot_has D))
  exact (under_test hd cl hx keep ht hk n j).trans (h _ (old hd cl _ _ _))

#print axioms zero_test
#print axioms value
#print axioms under_test
#print axioms test_le
#print axioms upper_iff

end Graviterra.ScalarIteration.History
end

end ScalarRealEnvelope
