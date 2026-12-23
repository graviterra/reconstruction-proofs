module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.Set.Image
public import Mathlib.Tactic.Abel
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part09
public import TetraStereo.Gaussian.Part10
public import TetraStereo.Gaussian.Part19

@[expose] public section

section ProbeSplit

/-!
# Graviterra — a graph probe in an internal direct sum

The projection P selects the first half. The partial map T vanishes
on the second half and carries the first half bijectively onto it.
The graph is a subset of the original group. These identities do not
require choosing a complement to a limiting quotient after the fact.
-/

noncomputable section
namespace Graviterra.Probe

open Set Function

variable {V : Type} [AddCommGroup V]

def window (P T : AddMonoid.End V) : Set V := {x | x - P x = T x}

def Complements (X Y : Set V) : Prop :=
  X ∩ Y = {0} ∧ ∀ z, ∃ x ∈ X, ∃ y ∈ Y, x + y = z

structure Split (P T : AddMonoid.End V) : Prop where
  pp : ∀ x, P (P x) = P x
  pt : ∀ x, P (T x) = 0
  tp : ∀ x, T (P x) = T x
  test : ∀ x, T x = 0 → P x = 0
  cover : ∀ y, P y = 0 → ∃ x, T x = y

variable {P T D : AddMonoid.End V}

theorem of_swap (hp : P * P = P) (hd : Bijective D) (hs : P * D + D * P = D) :
    Split P (D * P) := by
  have p (x : V) : P (P x) = P x := DFunLike.congr_fun hp x
  have s (x : V) : P (D x) + D (P x) = D x := DFunLike.congr_fun hs x
  refine ⟨p,fun x => ?_,fun x => congrArg D (p x),fun _ h => hd.1 (h.trans (map_zero D).symm),?_⟩
  · have e := s (P x)
    rw [p] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
  intro y hy
  obtain ⟨x,rfl⟩ := hd.2 y
  have e := s x
  rw [hy,zero_add] at e
  exact ⟨x,e⟩

theorem Split.kill (s : Split P T) {x} (h : P x = 0) : T x = 0 := by
  rw [← s.tp,h,map_zero]

theorem Split.graph (s : Split P T) :
    window P T = (fun x => x + T x) '' {x | P x = x} := by
  ext x
  constructor
  · intro hx
    refine ⟨P x,s.pp x,?_⟩
    change P x + T (P x) = x
    rw [s.tp,add_comm]
    exact (sub_eq_iff_eq_add.mp hx).symm
  rintro ⟨y,hy,rfl⟩
  change P y = y at hy
  change y + T y - P (y + T y) = T (y + T y)
  rw [map_add,s.pt,hy,add_zero,map_add,s.kill (s.pt _),add_zero,add_sub_cancel_left]

#print axioms of_swap
#print axioms Split.graph

end Graviterra.Probe

end
end ProbeSplit

section ProbeMeasure

/-!
# Graviterra — the normalized rank distance on unary arithmetic labels

This is the arithmetic rank metric via the canonical identification
of a vector with a tuple on a one-point index set. A pair of literal
complements has distance one and ranks summing to one.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Set

variable {S : System} {X Y Z : Set (Space S)}

def unary (X : Set (Space S)) : Set (Unit → Space S) := {x | x () ∈ X}

def dist (X Y : Set (Space S)) : ℝ := weight X + weight Y - 2 * weight (X ∩ Y)

lemma single : Hat.Single X ↔ Named (unary X) := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P,rfl⟩
  rintro ⟨P,e⟩
  exact ⟨P,Set.ext fun x => Set.ext_iff.mp e (fun _ => x)⟩

lemma single_cap (hx : Hat.Single X) (hy : Hat.Single Y) : Hat.Single (X ∩ Y) := by
  obtain ⟨A,rfl⟩ := hx
  obtain ⟨B,rfl⟩ := hy
  exact ⟨_,un_inf A B⟩

lemma trivial (S : System) : Hat.Single ({0} : Set (Space S)) :=
  ⟨⊥,(un_zero_iff _).mpr (dim_bot _ _)⟩

lemma weight_zero (S : System) : weight ({0} : Set (Space S)) = 0 := by
  rw [← (un_zero_iff (⊥ : Label S Unit)).mpr (dim_bot _ _),weight_un,dim_bot]

lemma weight_whole (S : System) : weight (Set.univ : Set (Space S)) = 1 := by
  have he : un (⊤ : Label S Unit) = univ := by rw [un,hat_top]; rfl
  rw [← he,weight_un,dim_top,Fintype.card_unit,Nat.cast_one]

lemma dist_gap : dist X Y = gap (unary X) (unary Y) := rfl

lemma dist_eq_zero : dist X X = 0 := by
  rw [dist,inter_self]
  ring

lemma dist_trivial (hx : Hat.Single X) : dist X {0} = weight X := by
  obtain ⟨P,rfl⟩ := hx
  have h : ({0} : Set (Space S)) ⊆ un P := singleton_subset_iff.mpr (hat_zero P)
  rw [dist,inter_eq_self_of_subset_right h,weight_zero]
  ring

lemma symmetry (X Y : Set (Space S)) : dist X Y = dist Y X := by
  rw [dist,dist,inter_comm,add_comm]

lemma triangle (hx : Hat.Single X) (hy : Hat.Single Y) (hz : Hat.Single Z) :
    dist X Z ≤ dist X Y + dist Y Z :=
  gap_triangle (single.mp hx) (single.mp hy) (single.mp hz)

lemma add_ranks (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y) :
    weight X + weight Y = 1 := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  have hi : dim (P ⊓ Q) = 0 := (un_zero_iff _).mp ((un_inf P Q).trans h.1)
  have he : hat (P ⊔ Q) = hat (⊤ : Label S Unit) := by
    rw [hat_sup,hat_top]
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨x,hx,y,hy,e⟩ := h.2 (z ())
    exact ⟨fun _ => x,hx,fun _ => y,hy,funext fun j => by cases j; exact e⟩
  rw [weight_un,weight_un,← dim_modular,hi,dim_eq_hat he,dim_top,Fintype.card_unit,
    Nat.cast_one,add_zero]

theorem maximal (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y) :
    dist X Y = 1 := by
  rw [dist,add_ranks hx hy h,h.1,weight_zero,mul_zero,sub_zero]

#print axioms dist_gap
#print axioms triangle
#print axioms add_ranks
#print axioms maximal

end Graviterra.Probe

end
end ProbeMeasure

section ProbeIsometry

/-!
# Graviterra — the graph probe and its images have arithmetic labels

An injective additive map with an arithmetic graph preserves the unary
rank and distance of arithmetic labels. The kernel of one lifted stage
equation realizes the probe inside the original space.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Function Set

variable {S : System} {X Y : Set (Space S)} {f : AddMonoid.End (Space S)}

theorem window_label (S : System) (A B : Operators S) :
    un (zeroSet S (1-A-B)) = window (liftEnd S A) (liftEnd S B) := by
  rw [kernel_hat,map_sub,map_sub,map_one]
  ext x
  change x - liftEnd S A x - liftEnd S B x = 0 ↔ _
  exact sub_eq_zero

lemma unary_map : unary (f '' X) = ScalarTable.act f Unit '' unary X := by
  ext u
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨fun _ => x,hx,funext fun i => by cases i; exact he⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x (),hx,rfl⟩

def Labeled (f : AddMonoid.End (Space S)) :=
  (ambient S).alg.has (ScalarTerms.graph f)

lemma mapped (hf : Labeled f) (hx : Hat.Single X) : Hat.Single (f '' X) := by
  rw [single,unary_map]
  exact ScalarTable.image_has (H := ambient S) (ScalarTable.act_has hf) (single.mp hx)

lemma same_weight (hf : Labeled f) (hi : Injective f) (hx : Hat.Single X) :
    weight (f '' X) = weight X := by
  have h : ScalarTable.part (ScalarTable.act f Unit) (unary X) = {0} := by
    refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨(ambient S).zero (single.mp hx),map_zero _⟩)
    intro x hx'
    exact funext fun i => hi ((congrFun hx'.2 i).trans (map_zero f).symm)
  have g : (ambient S).alg.has (ScalarTable.plot (ScalarTable.act f Unit)) :=
    ScalarTable.act_has hf
  have eq := ScalarTable.nullity (ranks S) g (single.mp hx)
  rw [h,(ranks S).empty,add_zero,← unary_map] at eq
  exact eq.symm

theorem same_distance (hf : Labeled f) (hi : Injective f) (hx : Hat.Single X) (hy : Hat.Single Y) :
    dist (f '' X) (f '' Y) = dist X Y := by
  rw [dist,dist,← Set.image_inter hi,same_weight hf hi hx,same_weight hf hi hy,
    same_weight hf hi (single_cap hx hy)]

theorem away (hf : Labeled f) (hi : Injective f) (hx : Hat.Single X)
    (hc : Complements (f '' X) X) (hy : Hat.Single Y) (he : f '' Y = Y) :
    1/2 ≤ dist X Y := by
  have h := triangle (mapped hf hx) hy hx
  have e := same_distance hf hi hx hy
  rw [he] at e
  rw [maximal (mapped hf hx) hx hc,e,symmetry Y X] at h
  linarith only [h]

theorem is_subspace [Module ℚ (Space S)] (hx : Hat.Single X) :
    ∃ L : Submodule ℚ (Space S), (L : Set (Space S)) = X := by
  obtain ⟨P,rfl⟩ := hx
  exact ⟨{ carrier := un P
           zero_mem' := hat_zero P
           add_mem' := fun h k => hat_add P h k
           smul_mem' := fun q _ h => hat_smul S P q h }, rfl⟩

#print axioms window_label
#print axioms mapped
#print axioms same_weight
#print axioms same_distance
#print axioms away
#print axioms is_subspace

end Graviterra.Probe

end
end ProbeIsometry

section ProbeSlopes

/-!
# Graviterra — complementary graphs from a field endomorphism

An additive representation of a field and a map intertwining it
with a field endomorphism σ give a probe whose images have slopes
a/σ(a). Equal slopes mean that the ratio is fixed by σ. Distinct
slopes give literal complements in the original additive group.
-/

noncomputable section
namespace Graviterra.Probe

open Set Function

variable {V K : Type} [AddCommGroup V] [Field K]
  {P T : AddMonoid.End V} (ρ : K →+* AddMonoid.End V) (σ : K →+* K)

def slope (σ : K →+* K) (a : K) : K := a / σ a

def line (P T : AddMonoid.End V) (a : K) := window P (ρ a * T)

lemma inverse_action {a : K} (ha : a ≠ 0) (x : V) : ρ a (ρ a⁻¹ x) = x := by
  change (ρ a * ρ a⁻¹) x = x
  rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  rfl

theorem invertible {a : K} (ha : a ≠ 0) : Bijective (ρ a) := by
  refine ⟨fun x y e => ?_,fun x => ⟨_,inverse_action ρ ha x⟩⟩
  have h (x : V) : ρ a⁻¹ (ρ a x) = x := by
    change (ρ a⁻¹ * ρ a) x = x
    rw [← map_mul,inv_mul_cancel₀ ha,map_one]
    rfl
  rw [← h x,e,h]

theorem slope_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    slope σ a = slope σ b ↔ σ (a/b) = a/b := by
  have na : σ a ≠ 0 := (IsUnit.map σ ha.isUnit).ne_zero
  have nb : σ b ≠ 0 := (IsUnit.map σ hb.isUnit).ne_zero
  rw [slope,slope,div_eq_div_iff na nb,map_div₀,div_eq_div_iff nb hb,mul_comm (σ a),eq_comm]

variable (hp : ∀ a x, P (ρ a x) = ρ a (P x))
  (ht : ∀ a x, T (ρ a x) = ρ (σ a) (T x))

include hp ht in
theorem moved {a : K} (ha : a ≠ 0) :
    ρ a '' window P T = line ρ P T (slope σ a) := by
  ext y
  obtain ⟨x,rfl⟩ := (invertible ρ ha).2 y
  rw [(invertible ρ ha).1.mem_set_image]
  change x - P x = T x ↔ ρ a x - P (ρ a x) = ρ (a / σ a) (T (ρ a x))
  have h : σ a ≠ 0 := (IsUnit.map σ ha.isUnit).ne_zero
  rw [hp,ht,← map_sub]
  change _ ↔ ρ a (x - P x) = (ρ (a / σ a) * ρ (σ a)) (T x)
  rw [← map_mul,div_mul_cancel₀ _ h,(invertible ρ ha).1.eq_iff]

variable (s : Split P T)

include s in
theorem separate {a b : K} (ne : a ≠ b) :
    line ρ P T a ∩ line ρ P T b = {0} := by
  ext x
  change (x - P x = ρ a (T x) ∧ x - P x = ρ b (T x)) ↔ x = 0
  constructor
  · rintro ⟨ha,hb⟩
    have hx : T x = 0 := by
      apply (invertible ρ (sub_ne_zero.mpr ne)).1
      rw [map_zero,map_sub]
      exact sub_eq_zero.mpr (ha.symm.trans hb)
    rw [s.test x hx,sub_zero,hx,map_zero] at ha
    exact ha
  rintro rfl
  simp

include s hp in
theorem complementary {a b : K} (ne : a ≠ b) :
    Complements (line ρ P T a) (line ρ P T b) := by
  refine ⟨separate ρ s ne,fun z => ?_⟩
  let w := ρ (a-b)⁻¹ (z - P z - ρ b (T z))
  have hw : P w = 0 := by
    unfold w
    rw [hp,map_sub P,map_sub P,s.pp,hp,s.pt,map_zero,sub_self,sub_zero,map_zero]
  obtain ⟨v,hv⟩ := s.cover w hw
  let x := P v + ρ a w
  have hx : x - P x = ρ a w := by
    unfold x
    rw [map_add,s.pp,hp,hw,map_zero,add_zero,add_sub_cancel_left]
  have tx : T x = w := by
    unfold x
    rw [map_add,s.tp,hv,s.kill (by rw [hp,hw,map_zero]),add_zero]
  refine ⟨x,?_,z-x,?_,by abel⟩
  · change x - P x = ρ a (T x)
    rw [tx,hx]
  change z - x - P (z-x) = ρ b (T (z-x))
  have he : ρ a w - ρ b w = z - P z - ρ b (T z) := by
    change (ρ a - ρ b) w = _
    rw [← map_sub]
    exact inverse_action ρ (sub_ne_zero.mpr ne) _
  rw [map_sub,map_sub,tx,map_sub,sub_sub_sub_comm,hx]
  calc
    _ = (ρ a w - ρ b w) + ρ b (T z) - ρ a w := by rw [he]; abel
    _ = _ := by abel

#print axioms invertible
#print axioms slope_iff
#print axioms moved
#print axioms separate
#print axioms complementary

end Graviterra.Probe

end
end ProbeSlopes

section ProbeRational

/-!
# Graviterra — projective separation over an arbitrary coefficient field

The slopes attached to two nonzero rational functions agree precisely
when their quotient is constant. The proof uses injectivity of the
cubing orbit for every nonconstant function, including presentations
whose numerator and denominator have equal degree.
-/

noncomputable section
namespace Graviterra.Probe

open Set Function Shear.CubicFunction

variable {V K : Type} [AddCommGroup V] [Field K]
  {P T : AddMonoid.End V} {ρ : RatFunc K →+* AddMonoid.End V}

def Same (a b : RatFunc K) := ∃ c : K, a / b = RatFunc.C c

theorem different : ¬Same (RatFunc.X : RatFunc K) 1 := by
  rintro ⟨c,h⟩
  rw [div_one,← RatFunc.algebraMap_X,← RatFunc.algebraMap_C] at h
  exact Polynomial.X_ne_C c (RatFunc.algebraMap_injective K h)

theorem ratio {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0) :
    slope (variablePower 1) a = slope (variablePower 1) b ↔ Same a b := by
  rw [slope_iff _ ha hb]
  constructor
  · intro e
    by_contra h
    have nc : Nonconstant (a/b) := fun c hc => h ⟨c,hc⟩
    exact (one_ne_zero : (1:ℕ) ≠ 0) (orbit_injective nc (e.trans (variablePower_zero _).symm))
  rintro ⟨c,h⟩
  rw [h,variablePower_C]

structure Cubic (P T : AddMonoid.End V) (ρ : RatFunc K →+* AddMonoid.End V) : Prop where
  split : Split P T
  pc : ∀ c, P * ρ (RatFunc.C c) = ρ (RatFunc.C c) * P
  tc : ∀ c, T * ρ (RatFunc.C c) = ρ (RatFunc.C c) * T
  px : P * ρ RatFunc.X = ρ RatFunc.X * P
  tx : T * ρ RatFunc.X = ρ RatFunc.X ^ 3 * T

variable (h : Cubic P T ρ)

include h

lemma Cubic.first (a : RatFunc K) (x : V) : P (ρ a x) = ρ a (P x) := by
  have e := transport ρ 0 P h.pc (by simpa using h.px) a
  rw [variablePower_zero] at e
  exact DFunLike.congr_fun e x

lemma Cubic.second (a : RatFunc K) (x : V) :
    T (ρ a x) = ρ (variablePower 1 a) (T x) :=
  DFunLike.congr_fun (transport ρ 1 T h.tc (by simpa using h.tx) a) x

theorem Cubic.image {a : RatFunc K} (ha : a ≠ 0) :
    ρ a '' window P T = line ρ P T (slope (variablePower 1) a) :=
  moved ρ _ h.first h.second ha

theorem Cubic.compare {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Same a b → ρ a '' window P T = ρ b '' window P T) ∧
    (¬Same a b → Complements (ρ a '' window P T) (ρ b '' window P T)) := by
  rw [h.image ha,h.image hb,← ratio ha hb]
  exact ⟨fun e => by rw [e],fun ne => complementary ρ h.first h.split ne⟩

theorem Cubic.test :
    Complements (ρ RatFunc.X '' window P T) (window P T) := by
  have e := (h.compare RatFunc.X_ne_zero one_ne_zero).2 different
  rw [map_one,show (1 : AddMonoid.End V) '' window P T = window P T from image_id _] at e
  exact e

#print axioms different
#print axioms ratio
#print axioms Cubic.image
#print axioms Cubic.compare
#print axioms Cubic.test

end Graviterra.Probe

end
end ProbeRational

section ProbeCode

/-!
# Graviterra — a single arithmetic subspace as a projective code

Every nonzero rational function sends the probe to a half-rank
arithmetic subspace. The image determines precisely its projective
class. Different classes give complementary images at distance one.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Set Function

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X : Set (Space S)}

structure Code (ρ : RatFunc K →+* AddMonoid.End (Space S)) (X : Set (Space S)) : Prop where
  labels : ∀ z, Labeled (ρ z)
  named : Hat.Single X
  half : weight X = 1/2
  equal : ∀ {a b}, a ≠ 0 → b ≠ 0 → Same a b → ρ a '' X = ρ b '' X
  apart : ∀ {a b}, a ≠ 0 → b ≠ 0 → ¬Same a b → Complements (ρ a '' X) (ρ b '' X)

theorem encode {P T : AddMonoid.End (Space S)} (s : Cubic P T ρ)
    (hg : ∀ z, Labeled (ρ z)) (hx : Hat.Single (window P T)) :
    Code ρ (window P T) := by
  have e := add_ranks (mapped (hg RatFunc.X) hx) hx s.test
  rw [same_weight (hg _) (invertible ρ RatFunc.X_ne_zero).1 hx] at e
  exact ⟨hg,hx,by linarith only [e],fun ha hb => (s.compare ha hb).1,
    fun ha hb => (s.compare ha hb).2⟩

namespace Code
variable (c : Code ρ X) {a b : RatFunc K}
include c

theorem image (ha : a ≠ 0) : Hat.Single (ρ a '' X) ∧ weight (ρ a '' X) = 1/2 :=
  ⟨mapped (c.labels _) c.named,(same_weight (c.labels _) (invertible ρ ha).1 c.named).trans c.half⟩

theorem subspace [Module ℚ (Space S)] (ha : a ≠ 0) :
    ∃ L : Submodule ℚ (Space S), (L : Set (Space S)) = ρ a '' X :=
  is_subspace (c.image ha).1

theorem separation (ha : a ≠ 0) (hb : b ≠ 0) (ne : ¬Same a b) :
    dist (ρ a '' X) (ρ b '' X) = 1 :=
  maximal (c.image ha).1 (c.image hb).1 (c.apart ha hb ne)

theorem recover (ha : a ≠ 0) (hb : b ≠ 0) : ρ a '' X = ρ b '' X ↔ Same a b := by
  refine ⟨fun h => ?_,c.equal ha hb⟩
  by_contra ne
  have t := c.separation ha hb ne
  rw [h,dist_eq_zero] at t
  exact zero_ne_one t

theorem metric (ha : a ≠ 0) (hb : b ≠ 0) [Decidable (Same a b)] :
    dist (ρ a '' X) (ρ b '' X) = if Same a b then 0 else 1 := by
  split_ifs with h
  · rw [c.equal ha hb h,dist_eq_zero]
  · exact c.separation ha hb h

theorem intersection (ha : a ≠ 0) (hb : b ≠ 0) [Decidable (Same a b)] :
    weight ((ρ a '' X) ∩ (ρ b '' X)) = if Same a b then 1/2 else 0 := by
  split_ifs with h
  · rw [c.equal ha hb h,inter_self,(c.image hb).2]
  · rw [(c.apart ha hb h).1,weight_zero]

end Code

#print axioms encode
#print axioms Code.image
#print axioms Code.subspace
#print axioms Code.separation
#print axioms Code.recover
#print axioms Code.metric
#print axioms Code.intersection

end Graviterra.Probe

end
end ProbeCode

section ProbeBase

/-!
# Graviterra — coefficient extension preserves the projective test

Extending the ground field preserves and reflects equality modulo
nonzero constants. In particular the rational identity test obtained
by restriction from the ordinary dyadic field is exactly the test over ℚ.
-/

noncomputable section
namespace Graviterra.Probe

open Shear.CubicFunction Polynomial
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [Field L] (f : K →+* L)

def base : RatFunc K →+* RatFunc L :=
  IsFractionRing.lift (g := (algebraMap L[X] (RatFunc L)).comp (mapRingHom f))
    ((RatFunc.algebraMap_injective L).comp (Polynomial.map_injective f f.injective))

lemma base_poly (p : K[X]) :
    base f (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map f) := by
  rw [base,IsFractionRing.lift_algebraMap]
  rfl

theorem base_C (c : K) : base f (RatFunc.C c) = RatFunc.C (f c) := by
  rw [← RatFunc.algebraMap_C,base_poly,map_C,RatFunc.algebraMap_C]

theorem base_X : base f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X,base_poly,map_X,RatFunc.algebraMap_X]

theorem base_cube (i : ℕ) (a : RatFunc K) :
    base f (variablePower i a) = variablePower i (base f a) := by
  have he : (base f).comp (variablePower i) = (variablePower i).comp (base f) := by
    apply IsLocalization.ringHom_ext K[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,RatFunc.algebraMap_C,variablePower_C,base_C]
    simp only [RingHom.comp_apply,RatFunc.algebraMap_X,variablePower_X,base_X,map_pow]
  exact DFunLike.congr_fun he a

theorem base_same (a b : RatFunc K) : Same (base f a) (base f b) ↔ Same a b := by
  unfold Same
  rw [← map_div₀]
  constructor
  · rintro ⟨c,h⟩
    by_contra ne
    have nc : Nonconstant (a/b) := fun d e => ne ⟨d,e⟩
    apply (one_ne_zero : (1:ℕ) ≠ 0)
    apply orbit_injective nc
    apply (base f).injective
    simp only [base_cube,h,variablePower_C]
  rintro ⟨c,e⟩
  exact ⟨f c,by rw [e,base_C]⟩

def rationalBase : RatFunc ℚ →+* RatFunc Dyadic.Field2 :=
  base (algebraMap ℚ Dyadic.Field2)

theorem rational_same (a b : RatFunc ℚ) : Same (rationalBase a) (rationalBase b) ↔ Same a b :=
  base_same _ _ _

#print axioms base_C
#print axioms base_X
#print axioms base_cube
#print axioms base_same
#print axioms rational_same

end Graviterra.Probe

end
end ProbeBase

section ProbeSlot

/-!
# Graviterra — a canonical pair of halves in each exterior tensor stage

The outermost tensor slot already consists of two identical halves.
Use the projection onto the first and the exchange of these halves,
on every frame separately. Both commute with the shear. The projection
also commutes with the cubing intertwiner. This removes any dependence
on a choice of pairing of the frames.
-/

noncomputable section
namespace Graviterra.Probe

open Shear

variable (V : Type) [AddCommGroup V]

def pick : AddMonoid.End (V × V) := diag 1 0

def exchange : AddMonoid.End (V × V) where
  toFun x := (x.2,x.1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pick_commutes (A : AddMonoid.End V) : pick V * diag A A = diag A A * pick V := by
  exact AddMonoidHom.ext fun _ => Prod.ext rfl (map_zero A).symm

lemma exchange_commutes (A : AddMonoid.End V) :
    exchange V * diag A A = diag A A * exchange V := rfl

lemma pick_exchange : pick V * exchange V + exchange V * pick V = exchange V := by
  exact AddMonoidHom.ext fun x => Prod.ext (add_zero x.2) (zero_add x.1)

def left (N : ℕ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => pick (Half (Stage N m))

def swap (N : ℕ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => exchange (Half (Stage N m))

variable (N m : ℕ)

lemma left_left : left N m * left N m = left N m := by cases m <;> rfl

lemma swap_swap : swap N m * swap N m = 1 := by cases m <;> rfl

lemma left_U : left N m * U N m = U N m * left N m := by
  cases m with
  | zero => rfl
  | succ m => exact pick_commutes _ (half (U N m))

lemma left_L : left N m * L N m = L N m * left N m := by
  cases m with
  | zero => rfl
  | succ m => exact pick_commutes _ (affineHalf (L N m) 3 0)

lemma swap_U : swap N m * U N m = U N m * swap N m := by
  cases m with
  | zero => rfl
  | succ m => exact exchange_commutes _ (half (U N m))

lemma left_swap (hm : 0 < m) :
    left N m * swap N m + swap N m * left N m = swap N m := by
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m => exact pick_exchange _

#print axioms left_left
#print axioms swap_swap
#print axioms left_U
#print axioms left_L
#print axioms swap_U
#print axioms left_swap

end Graviterra.Probe

end
end ProbeSlot

section ProbeTensor

/-!
# Graviterra — the two maps defining the actual Gaussian probe

All maps are lifted from endomorphisms at the original depths and
slot counts. The interchange swaps the halves of the outermost slot.
The transfer first projects, then exchanges, then acts by the
tensor cubing map on the second half.
-/

noncomputable section
namespace Graviterra.Probe

open Shear Hat Function

section
variable {V : Type} [AddCommGroup V] {p j d u : AddMonoid.End V}

structure Pairing (p j d u : AddMonoid.End V) : Prop where
  pp : p * p = p
  jj : j * j = 1
  pd : p * d = d * p
  pu : p * u = u * p
  ju : j * u = u * j
  pj : p * j + j * p = j

theorem Pairing.split (s : Pairing p j d u) (hd : Bijective d) :
    Split p (d * j * p) := by
  have e : Involutive j := fun x => DFunLike.congr_fun s.jj x
  have h : Bijective (d * j) := hd.comp e.bijective
  apply of_swap s.pp h
  rw [← mul_assoc,s.pd,mul_assoc,mul_assoc,← mul_add,s.pj]

theorem Pairing.shear (s : Pairing p j d u) (hd : d * u = u ^ 3 * d) :
    d * j * p * u = u ^ 3 * (d * j * p) := by
  rw [mul_assoc,s.pu,← mul_assoc _ u,mul_assoc d j u,s.ju,← mul_assoc d u j,hd]
  simp only [mul_assoc]

theorem Pairing.lift (S : System) (a b c v : Operators S)
    (s : ∀ n, Pairing (a n) (b n) (c n) (v n)) :
    Pairing (liftEnd S a) (liftEnd S b) (liftEnd S c) (liftEnd S v) ∧
      liftEnd S (c * b * a) = liftEnd S c * liftEnd S b * liftEnd S a := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).pp)
  · rw [← map_mul,← map_one (liftEnd S)]
    exact congrArg (liftEnd S) (funext fun n => (s n).jj)
  · rw [← map_mul,← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).pd)
  · rw [← map_mul,← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).pu)
  · rw [← map_mul,← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).ju)
  · rw [← map_mul,← map_mul,← map_add]
    exact congrArg (liftEnd S) (funext fun n => (s n).pj)
  rw [map_mul,map_mul]

theorem Pairing.frames (s : Pairing p j d u) (I : Type) :
    Pairing (repeatFrame I p) (repeatFrame I j) (repeatFrame I d) (repeatFrame I u) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← map_mul,s.pp]
  · rw [← map_mul,s.jj,map_one]
  · rw [← map_mul,← map_mul,s.pd]
  · rw [← map_mul,← map_mul,s.pu]
  · rw [← map_mul,← map_mul,s.ju]
  rw [← map_mul,← map_mul,← map_add,s.pj]

end

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def projectStage : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (left (depth n) (slots n))

def exchangeStage : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (swap (depth n) (slots n))

def transferStage : Operators (gaussian I u hu) :=
  stageCube I u hu * exchangeStage I u hu * projectStage I u hu

def project := liftEnd (gaussian I u hu) (projectStage I u hu)
def flip := liftEnd (gaussian I u hu) (exchangeStage I u hu)
def transfer := liftEnd (gaussian I u hu) (transferStage I u hu)

theorem pairing :
    Pairing (project I u hu) (flip I u hu) (cuber I u hu) (shear I u hu) ∧
    transfer I u hu = cuber I u hu * flip I u hu * project I u hu := by
  apply Pairing.lift (gaussian I u hu) (projectStage I u hu) (exchangeStage I u hu)
    (stageCube I u hu) (stageShear I u hu)
  intro n
  have h : 0 < slots n := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos n) 4)
  exact Pairing.frames (V := Core n) (p := left (depth n) (slots n))
    (j := swap (depth n) (slots n)) (d := L (depth n) (slots n)) (u := U (depth n) (slots n))
    ⟨left_left _ _,swap_swap _ _,left_L _ _,left_U _ _,swap_U _ _,left_swap _ _ h⟩ I

theorem project_shear :
    project I u hu * shear I u hu = shear I u hu * project I u hu := (pairing I u hu).1.pu

theorem tensor_split : Split (project I u hu) (transfer I u hu) := by
  rw [(pairing I u hu).2]
  exact (pairing I u hu).1.split (cuber_bijective I u hu)

theorem transfer_shear :
    transfer I u hu * shear I u hu = (shear I u hu)^3 * transfer I u hu := by
  rw [(pairing I u hu).2]
  exact (pairing I u hu).1.shear (cuber_shear I u hu)

#print axioms Pairing.lift
#print axioms pairing
#print axioms project_shear
#print axioms tensor_split
#print axioms transfer_shear

end Graviterra.Probe

end
end ProbeTensor

section ProbeConcrete

/-!
# Graviterra — one explicit subspace for the original Gaussian shear

The same arithmetic graph works independently of the coefficients.
It detects all rational functions of the shear over the ordinary
dyadic field, and its restriction detects precisely the projective
classes over ℚ. The abstract version only uses centrality of constants,
arithmetic graphs of values, and the value of the indeterminate.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Function Gaussian

theorem Code.restrict {K L : Type} [Field K] [Field L] {S : System}
    {ρ : RatFunc L →+* AddMonoid.End (Space S)} {X : Set (Space S)}
    (c : Code ρ X) (f : K →+* L) : Code (ρ.comp (base f)) X := by
  refine ⟨fun _ => c.labels _,c.named,c.half,?_,?_⟩
  · intro a b ha hb h
    exact c.equal (IsUnit.map (base f) ha.isUnit).ne_zero
      (IsUnit.map (base f) hb.isUnit).ne_zero ((base_same f a b).mpr h)
  intro a b ha hb h
  exact c.apart (IsUnit.map (base f) ha.isUnit).ne_zero
    (IsUnit.map (base f) hb.isUnit).ne_zero (mt (base_same f a b).mp h)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def sensor : Set (V I u hu) := window (project I u hu) (transfer I u hu)

def sensorLabel : Label (model I u hu) Unit :=
  zeroSet _ (1 - projectStage I u hu - transferStage I u hu)

theorem sensor_label : un (sensorLabel I u hu) = sensor I u hu :=
  window_label (model I u hu) (projectStage I u hu) (transferStage I u hu)

theorem sensor_graph :
    sensor I u hu = (fun x => x + transfer I u hu x) '' {x | project I u hu x = x} :=
  (tensor_split I u hu).graph

variable {K : Type} [Field K]

theorem cubic_data (ρ : RatFunc K →+* AddMonoid.End (V I u hu))
    (hx : ρ RatFunc.X = Shear.shear I u hu)
    (hc : ∀ a, ScalarTable.Central (ambient (model I u hu)) (ρ (RatFunc.C a))) :
    Cubic (project I u hu) (transfer I u hu) ρ := by
  refine ⟨tensor_split I u hu,fun a => ?_,fun a => ?_,?_,?_⟩
  · exact AddMonoidHom.ext fun x => ((hc a).2 _ (has_graph _ (projectStage I u hu)) x).symm
  · exact AddMonoidHom.ext fun x => ((hc a).2 _ (has_graph _ (transferStage I u hu)) x).symm
  · rw [hx]
    exact project_shear I u hu
  rw [hx]
  exact transfer_shear I u hu

theorem central_code (ρ : RatFunc K →+* AddMonoid.End (V I u hu))
    (hx : ρ RatFunc.X = Shear.shear I u hu)
    (hc : ∀ a, ScalarTable.Central (ambient (model I u hu)) (ρ (RatFunc.C a)))
    (hg : ∀ z, Labeled (ρ z)) : Code ρ (sensor I u hu) :=
  encode (cubic_data I u hu ρ hx hc) hg ⟨sensorLabel I u hu,sensor_label I u hu⟩

theorem dyadic_code : Code (shearFunctions I u hu) (sensor I u hu) := by
  refine central_code I u hu _ (shearFunctions_X I u hu) ?_ (shearFunctions_graph I u hu)
  intro c
  rw [shearFunctions_C]
  exact ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

def rationalFunctions : RatFunc ℚ →+* AddMonoid.End (V I u hu) :=
  (shearFunctions I u hu).comp rationalBase

theorem rational_X : rationalFunctions I u hu RatFunc.X = Shear.shear I u hu := by
  change shearFunctions I u hu (base (algebraMap ℚ Dyadic.Field2) RatFunc.X) = _
  rw [base_X,shearFunctions_X]

theorem rational_C (q : ℚ) : rationalFunctions I u hu (RatFunc.C q) =
    action I u hu (algebraMap ℚ Dyadic.Field2 q) := by
  change shearFunctions I u hu (base (algebraMap ℚ Dyadic.Field2) (RatFunc.C q)) = _
  rw [base_C,shearFunctions_C]

lemma rational_value {W : Type} [AddCommGroup W] [Module ℚ W]
    (f : ℚ →+* AddMonoid.End W) (q : ℚ) (x : W) : f q x = q • x := by
  have e := congrArg f (Rat.den_mul_eq_num q)
  rw [map_mul,map_natCast,map_intCast] at e
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply smul_right_injective _ hd
  change (q.den : ℚ) • f q x = (q.den : ℚ) • q • x
  rw [← mul_smul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun e x

theorem rational_scalar [Module ℚ (V I u hu)] (q : ℚ) (x : V I u hu) :
    rationalFunctions I u hu (RatFunc.C q) x = q • x :=
  rational_value ((rationalFunctions I u hu).comp RatFunc.C) q x

theorem rational_code : Code (rationalFunctions I u hu) (sensor I u hu) :=
  (dyadic_code I u hu).restrict (algebraMap ℚ Dyadic.Field2)

theorem gaussian_probe :
    Hat.Single (sensor I u hu) ∧ weight (sensor I u hu) = 1/2 ∧
    Code (shearFunctions I u hu) (sensor I u hu) ∧
    Code (rationalFunctions I u hu) (sensor I u hu) :=
  ⟨(dyadic_code I u hu).named,(dyadic_code I u hu).half,dyadic_code I u hu,rational_code I u hu⟩

#print axioms Code.restrict
#print axioms sensor_label
#print axioms sensor_graph
#print axioms cubic_data
#print axioms central_code
#print axioms dyadic_code
#print axioms rational_X
#print axioms rational_C
#print axioms rational_scalar
#print axioms rational_code
#print axioms gaussian_probe

end Graviterra.Probe

end
end ProbeConcrete

section ProbeRadius

/-!
# Graviterra — exact robustness and distance from the old observations

An arbitrary arithmetic observation of error strictly below one half
determines at most one projective class. At equality the zero subspace
fits every class. Every label fixed by the shear is at least a half
unit from every codeword, and zero attains that lower bound.
-/

noncomputable section
namespace Graviterra.Probe.Code

open Hat Set Function

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X Y : Set (Space S)}
  (c : Code ρ X) {a b : RatFunc K}

include c

theorem unique (ha : a ≠ 0) (hb : b ≠ 0) (hy : Hat.Single Y)
    (ea : dist (ρ a '' X) Y < 1/2) (eb : dist (ρ b '' X) Y < 1/2) :
    Same a b := by
  by_contra h
  have u := triangle (c.image ha).1 hy (c.image hb).1
  rw [c.separation ha hb h,symmetry Y _] at u
  linarith only [u,ea,eb]

theorem tie (ha : a ≠ 0) : dist (ρ a '' X) {0} = 1/2 :=
  (dist_trivial (c.image ha).1).trans (c.image ha).2

theorem shifted (ha : a ≠ 0) :
    Complements (ρ RatFunc.X '' (ρ a '' X)) (ρ a '' X) := by
  have h : ¬Same (RatFunc.X * a) a := by
    rintro ⟨z,h⟩
    rw [mul_div_cancel_right₀ _ ha] at h
    exact different (K := K) ⟨z,by rw [div_one,h]⟩
  have t := c.apart (mul_ne_zero RatFunc.X_ne_zero ha) ha h
  rw [map_mul] at t
  rw [Set.image_image]
  exact t

theorem old_bound (ha : a ≠ 0) (hy : Hat.Single Y) (h : ρ RatFunc.X '' Y = Y) :
    1/2 ≤ dist (ρ a '' X) Y :=
  away (c.labels RatFunc.X) (invertible ρ RatFunc.X_ne_zero).1
    (c.image ha).1 (c.shifted ha) hy h

theorem probe_bound (hy : Hat.Single Y) (h : ρ RatFunc.X '' Y = Y) : 1/2 ≤ dist X Y := by
  have e := c.old_bound one_ne_zero hy h
  rw [map_one,show (1 : AddMonoid.End (Space S)) '' X = X from image_id _] at e
  exact e

theorem not_fixed : ρ RatFunc.X '' X ≠ X := by
  intro h
  have e := c.probe_bound c.named h
  rw [dist_eq_zero] at e
  norm_num at e

theorem sharp : ∃ Y : Set (Space S), Hat.Single Y ∧ ρ RatFunc.X '' Y = Y ∧
    (∀ a, a ≠ 0 → dist (ρ a '' X) Y = 1/2) ∧
    ∃ a b : RatFunc K, a ≠ 0 ∧ b ≠ 0 ∧ ¬Same a b := by
  refine ⟨{0},trivial S,?_,fun _ => c.tie,RatFunc.X,1,RatFunc.X_ne_zero,one_ne_zero,different⟩
  rw [Set.image_singleton,map_zero]

#print axioms unique
#print axioms tie
#print axioms shifted
#print axioms old_bound
#print axioms probe_bound
#print axioms not_fixed
#print axioms sharp

end Graviterra.Probe.Code

end
end ProbeRadius

section ProbeObserved

/-!
# Graviterra — the probe is outside the completed observation diagram

The original diagram is allowed finite-arity operations and rank
limits. All of its labels are fixed as sets by every nonzero hidden
rational function. Every image of the new probe is a distance at
least 1/2 from every original unary label. Zero attains the bound.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Gaussian Set ScalarTerms

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X Y : Set (Space S)}
  {D : Old (Space S)}

def Invisible (D : Old (Space S)) (ρ : RatFunc K →+* AddMonoid.End (Space S)) :=
  ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, D.has P →
    ∀ a, a ≠ 0 → (fun v => ρ a ∘ v) '' P = P

lemma Invisible.one (s : Invisible D ρ) (h : D.has (unary Y)) {a} (ha : a ≠ 0) :
    ρ a '' Y = Y := by
  have e := s h a ha
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact e.subset (show (fun _ : Unit => ρ a x) ∈ (fun v => ρ a ∘ v) '' unary Y from
      ⟨fun _ => x,hx,rfl⟩)
  intro hy
  obtain ⟨x,hx,hxy⟩ := e.symm.subset (show (fun _ : Unit => y) ∈ unary Y from hy)
  exact ⟨x (),hx,congrFun hxy ()⟩

def Beyond (D : Old (Space S)) (ρ : RatFunc K →+* AddMonoid.End (Space S))
    (X : Set (Space S)) :=
  (¬ D.has (unary X)) ∧
    ∀ a, a ≠ 0 → (¬ D.has (unary (ρ a '' X))) ∧
      (∀ Y, D.has (unary Y) → 1/2 ≤ dist (ρ a '' X) Y) ∧
      ∃ Y, D.has (unary Y) ∧ dist (ρ a '' X) Y = 1/2

theorem Code.beyond (c : Code ρ X) (h : Invisible D ρ) (i : InAmbient (ambient S) D) :
    Beyond D ρ X := by
  refine ⟨fun he => c.not_fixed (h.one he RatFunc.X_ne_zero),fun a ha => ?_⟩
  have b (Y : Set (Space S)) (hy : D.has (unary Y)) : 1/2 ≤ dist (ρ a '' X) Y :=
    c.old_bound ha (single.mpr (i hy)) (h.one hy RatFunc.X_ne_zero)
  refine ⟨?_,b,{0},?_,c.tie ha⟩
  · intro he
    have e := b _ he
    rw [dist_eq_zero] at e
    norm_num at e
  have ht : unary ({0} : Set (Space S)) = {0} := by
    ext x
    change x () = 0 ↔ x = 0
    exact ⟨fun e => funext fun j => by cases j; exact e,by rintro rfl; rfl⟩
  rw [ht]
  exact ScalarTable.bot_has D

theorem Invisible.restrict {L : Type} [Field L] (s : Invisible D ρ) (f : L →+* K) :
    Invisible D (ρ.comp (base f)) :=
  fun {_} [_] {_} h _ ha => s h _ (IsUnit.map (base f) ha.isUnit).ne_zero

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem old_fixed : Invisible (observed I u hu) (shearFunctions I u hu) := by
  intro J _ P hp
  exact shearFunctions_fixed I u hu P ((experiment I u hu).old hp)
    (keep_shear u hu (codes I) hp)

theorem dyadic_beyond : Beyond (observed I u hu) (shearFunctions I u hu) (sensor I u hu) :=
  (dyadic_code I u hu).beyond (old_fixed I u hu) (experiment I u hu).old

theorem rational_beyond :
    Beyond (observed I u hu) (rationalFunctions I u hu) (sensor I u hu) :=
  (rational_code I u hu).beyond (Invisible.restrict (old_fixed I u hu) (algebraMap ℚ Dyadic.Field2))
    (experiment I u hu).old

#print axioms Invisible.one
#print axioms Code.beyond
#print axioms Invisible.restrict
#print axioms old_fixed
#print axioms dyadic_beyond
#print axioms rational_beyond

end Graviterra.Probe

end
end ProbeObserved

section ProbeSeven

/-!
# Graviterra — one additional probe on the concrete seven-reading model

On the original 168-frame space, one fixed rational subspace of
normalized rank 1/2 distinguishes the nonzero rational functions
of the shear modulo constants. The same subspace works over both
the ordinary dyadic field and ℚ. Every physical report and every
old predicate has a constant image under the hidden units.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Gaussian Gaussian.Seven

variable {K : Type} [Field K]

def Exact {S : System} (ρ : RatFunc K →+* AddMonoid.End (Space S))
    (X : Set (Space S)) : Prop :=
  ∀ a b, a ≠ 0 → b ≠ 0 →
    let A := ρ a '' X
    let B := ρ b '' X
    (A = B ↔ ∃ c : K, a/b = RatFunc.C c) ∧
    weight A = 1/2 ∧ weight B = 1/2 ∧
    ((Same a b ∧ dist A B = 0 ∧ weight (A ∩ B) = 1/2) ∨
      (¬Same a b ∧ dist A B = 1 ∧ weight (A ∩ B) = 0 ∧ Complements A B))

theorem Code.exact_test {S : System} {ρ : RatFunc K →+* AddMonoid.End (Space S)}
    {X : Set (Space S)} (c : Code ρ X) : Exact ρ X := by
  intro a b ha hb
  refine ⟨c.recover ha hb,(c.image ha).2,(c.image hb).2,?_⟩
  by_cases h : Same a b
  · refine Or.inl ⟨h,?_,?_⟩
    · rw [c.equal ha hb h,dist_eq_zero]
    rw [c.equal ha hb h,Set.inter_self,(c.image hb).2]
  exact Or.inr ⟨h,c.separation ha hb h,by rw [(c.apart ha hb h).1,weight_zero],c.apart ha hb h⟩

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

section
variable [Module ℚ (W u hu)]

structure Findings (ρ : RatFunc K →+* AddMonoid.End (W u hu)) : Prop where
  variable_eq : ρ RatFunc.X = U u hu
  code : Code ρ (sensor Γ u hu)
  test : Exact ρ (sensor Γ u hu)
  invisible : Invisible (observed Γ u hu) ρ
  original : Invisible (bare Γ u hu) ρ
  beyond : Beyond (observed Γ u hu) ρ (sensor Γ u hu)
  reports_fixed : ∀ (B : Shear.Frames Γ) (p : Shear.Tests Γ) (J : Type) [Fintype J],
    ∀ a, a ≠ 0 →
      let P := hat (Shear.frameCut (reports B p) J u hu)
      (fun v => ρ a ∘ v) '' P = P

theorem findings {ρ : RatFunc K →+* AddMonoid.End (W u hu)} (hx : ρ RatFunc.X = U u hu)
    (co : Code ρ (sensor Γ u hu)) (h : Invisible (observed Γ u hu) ρ) :
    Findings u hu ρ := by
  refine ⟨hx,co,co.exact_test,h,?_,co.beyond h (experiment Γ u hu).old,?_⟩
  · intro J _ P hp
    exact h (bare_observed u hu hp)
  intro B p J _
  exact h (contains_reports u hu B p J)

end

theorem seven_probe :
    letI := scalars Γ u hu
    Fintype.card Γ = 168 ∧
    (∃ L : Submodule ℚ (W u hu), (L : Set (W u hu)) = sensor Γ u hu) ∧
    Hat.Single (sensor Γ u hu) ∧ weight (sensor Γ u hu) = 1/2 ∧
    Findings u hu (shearFunctions Γ u hu) ∧ Findings u hu (rationalFunctions Γ u hu) := by
  let _ := scalars Γ u hu
  have c := dyadic_code Γ u hu
  have h : Invisible (observed Γ u hu) (shearFunctions Γ u hu) := old_fixed Γ u hu
  exact ⟨Binary.order,is_subspace c.named,c.named,c.half,
    findings u hu (shearFunctions_X Γ u hu) c h,
    findings u hu (rational_X Γ u hu) (rational_code Γ u hu)
      (Invisible.restrict h (algebraMap ℚ Dyadic.Field2))⟩

theorem unconditional :
    ∃ (v : Ultrafilter ℕ) (hv : (v : Filter ℕ) ≤ Filter.atTop),
    letI := scalars Γ v hv
    Hat.Single (sensor Γ v hv) ∧ weight (sensor Γ v hv) = 1/2 ∧
    Findings v hv (shearFunctions Γ v hv) ∧ Findings v hv (rationalFunctions Γ v hv) := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
  exact ⟨v,hv,(seven_probe v hv).2.2⟩

#print axioms Code.exact_test
#print axioms findings
#print axioms seven_probe
#print axioms unconditional

end Graviterra.Probe

end
end ProbeSeven
