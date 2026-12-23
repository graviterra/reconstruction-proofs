module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part25

@[expose] public section

section ProbeHeight

/-!
# Graviterra — a simultaneous ambiguity at every scalar kernel

For every integral scalar sequence, the intersection of its kernel
with every codeword has exactly half the kernel's rank. All these
kernels are at distance 1/2 from every codeword simultaneously. This
uses actual splitting into complementary images and scalar invariance
of each arithmetic label.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Set Function

variable {S : System} {X Y : Set (Space S)} {A : AddMonoid.End (Space S)}
  (b : ℕ → ℤ)

def strip (S : System) (b : ℕ → ℤ) := {x | scalarSeq S b x = 0}

lemma strip_named (S : System) (b : ℕ → ℤ) : Hat.Single (strip S b) :=
  ⟨_,kernel_hat S (fun n => (b n : AddMonoid.End (S.V n)))⟩

lemma keeps_strip (h : Labeled A) (hi : Injective A) (x : Space S) :
    A x ∈ strip S b ↔ x ∈ strip S b := by
  change scalarSeq S b (A x) = 0 ↔ scalarSeq S b x = 0
  rw [scalarSeq_commute S b h]
  exact ⟨fun e => hi (e.trans (map_zero A).symm),fun e => by rw [e,map_zero]⟩

lemma strip_image (h : Labeled A) (hi : Injective A) (X : Set (Space S)) :
    A '' (X ∩ strip S b) = (A '' X) ∩ strip S b := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(keeps_strip b h hi _).mpr hk⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  exact ⟨x,⟨hx,(keeps_strip b h hi _).mp hk⟩,rfl⟩

lemma strip_fixed (h : Labeled A) (hi : Bijective A) :
    A '' strip S b = strip S b := by
  ext y
  obtain ⟨x,rfl⟩ := hi.2 y
  rw [hi.1.mem_set_image,keeps_strip b h hi.1]

lemma scalar_inside (hx : Hat.Single X) {x} (h : x ∈ X) : scalarSeq S b x ∈ X :=
  scalarSeq_preserve S b (single.mp hx) (fun _ : Unit => x) h

lemma negative (hx : Hat.Single X) {x} (h : x ∈ X) : -x ∈ X := by
  obtain ⟨P,rfl⟩ := hx
  rw [← zero_sub]
  exact hat_sub P (y := fun _ : Unit => x) (hat_zero P) h

lemma split_strip (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y)
    (z : Space S) (hz : z ∈ strip S b) :
    ∃ x ∈ X ∩ strip S b, ∃ y ∈ Y ∩ strip S b, x + y = z := by
  obtain ⟨x,hx',y,hy',rfl⟩ := h.2 z
  change scalarSeq S b (x + y) = 0 at hz
  rw [map_add] at hz
  have hv : scalarSeq S b x = 0 := by
    refine h.1.subset (show scalarSeq S b x ∈ X ∩ Y from ⟨scalar_inside b hx hx',?_⟩)
    rw [(show scalarSeq S b x = 0 - scalarSeq S b y from eq_sub_iff_add_eq.mpr hz),zero_sub]
    exact negative hy (scalar_inside b hy hy')
  rw [hv,zero_add] at hz
  exact ⟨x,⟨hx',hv⟩,y,⟨hy',hz⟩,rfl⟩

theorem strip_rank (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y) :
    weight (X ∩ strip S b) + weight (Y ∩ strip S b) = weight (strip S b) := by
  obtain ⟨P,hP⟩ := single_cap hx (strip_named S b)
  obtain ⟨Q,hQ⟩ := single_cap hy (strip_named S b)
  have hi : dim (P ⊓ Q) = 0 := by
    apply (un_zero_iff _).mp
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (hat_zero _))
    rw [un_inf,hP,hQ]
    exact fun _ hz => h.1.subset ⟨hz.1.1,hz.2.1⟩
  have hs : un (P ⊔ Q) = strip S b := by
    unfold un
    rw [hat_sup]
    ext z
    constructor
    · rintro ⟨x,hx',y,hy',e⟩
      have h₁ : scalarSeq S b (x ()) = 0 := (hP.subset (show x () ∈ un P from hx')).2
      have h₂ : scalarSeq S b (y ()) = 0 := (hQ.subset (show y () ∈ un Q from hy')).2
      change scalarSeq S b z = 0
      rw [← (show x () + y () = z from congrFun e ()),map_add,h₁,h₂,add_zero]
    intro hz
    obtain ⟨x,hx',y,hy',e⟩ := split_strip b hx hy h z hz
    exact ⟨fun _ => x,hP.symm.subset hx',fun _ => y,hQ.symm.subset hy',funext fun _ => e⟩
  rw [← hP,← hQ,weight_un,weight_un,← dim_modular,hi,add_zero,← weight_un,hs]

variable {K : Type} [Field K] {ρ : RatFunc K →+* AddMonoid.End (Space S)}
  (c : Code ρ X)

include c in
theorem Code.strip_profile {a : RatFunc K} (ha : a ≠ 0) :
    weight ((ρ a '' X) ∩ strip S b) = weight (strip S b)/2 ∧
    dist (ρ a '' X) (strip S b) = 1/2 := by
  have hx := (c.image ha).1
  have hg := c.labels RatFunc.X
  have inj := (invertible ρ RatFunc.X_ne_zero).1
  have h := strip_rank b (mapped hg hx) hx (c.shifted ha)
  rw [← strip_image b hg inj,same_weight hg inj (single_cap hx (strip_named S b))] at h
  rw [dist,(c.image ha).2]
  constructor <;> linarith only [h]

#print axioms strip_named
#print axioms strip_fixed
#print axioms split_strip
#print axioms strip_rank
#print axioms Code.strip_profile

end Graviterra.Probe

end
end ProbeHeight

section HatArithmeticBits

/-!
# Graviterra — dyadic valuation truncated at finite depth

The divisor is characterized by a Bézout identity. This description covers
zero and makes multiplication exact up to truncation at the stage depth.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

theorem decompose (N : ℕ) (a : ℤ) :
    ∃ k ≤ N, (2:ℤ)^k ∣ a ∧ ∃ x y : ℤ, (2:ℤ)^k = a*x + 2^N*y := by
  have hd : Int.gcd a (2^N) ∣ (2:ℕ)^N := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.gcd_dvd_right a (2^N)
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hc : (↑(Int.gcd a (2^N)) : ℤ) = 2^k := by rw [he]; simp
  refine ⟨k,hk,hc ▸ Int.gcd_dvd_left a (2^N),Int.gcdA a (2^N),Int.gcdB a (2^N),?_⟩
  exact hc.symm.trans (Int.gcd_eq_gcd_ab _ _)

def bits (N : ℕ) (a : ℤ) := (decompose N a).choose

lemma bits_le (N : ℕ) (a : ℤ) : bits N a ≤ N := (decompose N a).choose_spec.1

lemma bits_dvd (N : ℕ) (a : ℤ) : (2:ℤ)^bits N a ∣ a :=
  (decompose N a).choose_spec.2.1

lemma bits_bezout (N : ℕ) (a : ℤ) :
    ∃ x y : ℤ, (2:ℤ)^bits N a = a*x + 2^N*y := (decompose N a).choose_spec.2.2

lemma le_exponent {i j : ℕ} (h : (2:ℤ)^i ∣ 2^j) : i ≤ j := by
  apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
  exact_mod_cast h

lemma le_bits {N k : ℕ} {a : ℤ} (hk : k ≤ N) : k ≤ bits N a ↔ (2:ℤ)^k ∣ a := by
  refine ⟨fun h => (pow_dvd_pow _ h).trans (bits_dvd N a),?_⟩
  intro h
  obtain ⟨x,y,he⟩ := bits_bezout N a
  apply le_exponent
  rw [he]
  exact Int.dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _)

theorem bits_mul (N : ℕ) (a b : ℤ) :
    bits N (a*b) = min N (bits N a + bits N b) := by
  apply le_antisymm
  · refine le_min (bits_le _ _) (le_exponent ?_)
    obtain ⟨x,y,ha⟩ := bits_bezout N a
    obtain ⟨z,w,hb⟩ := bits_bezout N b
    rw [pow_add,ha,hb,show (a*x + 2^N*y)*(b*z + 2^N*w) =
      a*b*(x*z) + 2^N*(a*x*w+y*b*z+2^N*y*w) by ring]
    exact Int.dvd_add (dvd_mul_of_dvd_left (bits_dvd N _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (bits_le N _)) _)
  apply (le_bits (min_le_left _ _)).mpr
  refine (pow_dvd_pow _ (min_le_right _ _)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (bits_dvd N a) (bits_dvd N b)

theorem bits_add (N : ℕ) (a b : ℤ) :
    min (bits N a) (bits N b) ≤ bits N (a+b) := by
  apply (le_bits ((min_le_left _ _).trans (bits_le _ _))).mpr
  exact Int.dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans (bits_dvd N a))
    ((pow_dvd_pow _ (min_le_right _ _)).trans (bits_dvd N b))

theorem bits_power (N k : ℕ) : bits N (2^k) = min N k := by
  refine le_antisymm (le_min (bits_le _ _) (le_exponent (bits_dvd _ _))) ?_
  exact (le_bits (min_le_left _ _)).mpr (pow_dvd_pow _ (min_le_right _ _))

#print axioms decompose
#print axioms le_bits
#print axioms bits_mul
#print axioms bits_add
#print axioms bits_power

end Graviterra.Hat.Arithmetic

end
end HatArithmeticBits

section HatArithmeticPeel

/-!
# Graviterra — lifting a high power past one cyclic quotient direction

Choose a longest cyclic direction in the quotient. A multiple of its
generator divisible by 2^h in the quotient is already divisible by 2^h
along that cyclic direction. This is the only divisibility needed for
the denominator argument.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N h k : ℕ}

def Killed (N : ℕ) (A : Type) [AddCommGroup A] : Prop := ∀ a : A, (2^N : ℕ) • a = 0

theorem longest [Finite A] (hN : Killed N A) (D : AddSubgroup A) :
    ∃ u : A, ∃ k ≤ N, addOrderOf (QuotientAddGroup.mk' D u) = 2^k ∧
      ∀ x : A, (2^k : ℕ) • QuotientAddGroup.mk' D x = 0 := by
  let _ := Fintype.ofFinite A
  let q := QuotientAddGroup.mk' D
  have hp (a : A) : ∃ j ≤ N, addOrderOf (q a) = 2^j := by
    rw [← Nat.dvd_prime_pow Nat.prime_two,addOrderOf_dvd_iff_nsmul_eq_zero,
      ← map_nsmul,hN,map_zero]
  choose d hd using hp
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine ⟨u,d u,(hd u).1,(hd u).2,fun x => ?_⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,(hd x).2]
  exact pow_dvd_pow _ (hu x (Finset.mem_univ _))

theorem peel {D : AddSubgroup A} {u x : A} (hk : h ≤ k)
    (ho : addOrderOf (QuotientAddGroup.mk' D u) = 2^k)
    (hx : (2^k : ℕ) • QuotientAddGroup.mk' D x = 0)
    (he : (2^h : ℕ) • x ∈ AddSubgroup.zmultiples u ⊔ D) :
    ∃ z ∈ AddSubgroup.zmultiples u, (2^h : ℕ) • (x-z) ∈ D := by
  let q := QuotientAddGroup.mk' D
  obtain ⟨z,hz,y,hy,hyz⟩ := AddSubgroup.mem_sup.mp he
  obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  have cast (j : ℕ) : (2:ℤ)^j = ↑((2:ℕ)^j) := by simp
  have hm : (2:ℤ)^h • q x = a • q u := by
    rw [cast,natCast_zsmul,← map_nsmul,← hyz,map_add,map_zsmul,
      show q y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy,add_zero]
  have hd : ((2 : ℤ)^(k-h) * 2^h) ∣ (2:ℤ)^(k-h) * a := by
    rw [← pow_add,Nat.sub_add_cancel hk,cast k,← ho,
      addOrderOf_dvd_iff_zsmul_eq_zero,mul_smul,← hm,← mul_smul,
      ← pow_add,Nat.sub_add_cancel hk,cast k,natCast_zsmul]
    exact hx
  obtain ⟨b,hb⟩ := (mul_dvd_mul_iff_left (pow_ne_zero (k-h) (by decide : (2:ℤ) ≠ 0))).mp hd
  refine ⟨b • u,AddSubgroup.mem_zmultiples_iff.mpr ⟨b,rfl⟩,?_⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q _ = 0
  rw [map_nsmul,map_sub,map_zsmul,smul_sub,sub_eq_zero]
  simpa only [← natCast_zsmul,Int.natCast_pow,Nat.cast_ofNat,hb,mul_smul] using hm

#print axioms longest
#print axioms peel

end Graviterra.Hat.Arithmetic

end
end HatArithmeticPeel

section HatArithmeticFree

/-!
# Graviterra — free dyadic alphabets and literal additive lifts

A basis is needed only at a single finite stage. We keep the lifting
statement in additive groups, so no compatibility of extra module instances
is needed in applications.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A B X Y : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup Y] {N : ℕ}

abbrev RingAt (N : ℕ) := ZMod (2^N)

def Free (N : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  ∃ (I : Type) (_ : Fintype I), Nonempty (A ≃+ (I → RingAt N))

theorem Free.cyclic (N : ℕ) : Free N (RingAt N) :=
  ⟨Unit,inferInstance,⟨(AddEquiv.funUnique Unit (RingAt N)).symm⟩⟩

theorem Free.prod (h : Free N A) (g : Free N B) : Free N (A × B) := by
  obtain ⟨I,fi,⟨e⟩⟩ := h
  obtain ⟨J,fj,⟨f⟩⟩ := g
  let b : (I ⊕ J → RingAt N) ≃+ (I → RingAt N) × (J → RingAt N) :=
    { Equiv.sumArrowEquivProdArrow I J (RingAt N) with map_add' := by intros; rfl }
  exact ⟨I ⊕ J,inferInstance,⟨(e.prodCongr f).trans b.symm⟩⟩

theorem Free.power (h : Free N A) (J : Type) [Fintype J] : Free N (J → A) := by
  obtain ⟨I,fi,⟨e⟩⟩ := h
  let b : (J × I → RingAt N) ≃+ (J → I → RingAt N) :=
    { Equiv.curry J I (RingAt N) with map_add' := by intros; rfl }
  exact ⟨J × I,inferInstance,⟨(AddEquiv.arrowCongr (Equiv.refl J) e).trans b.symm⟩⟩

theorem Free.killed (h : Free N A) : Killed N A := by
  obtain ⟨I,_,⟨e⟩⟩ := h
  intro a
  apply e.injective
  rw [map_nsmul,map_zero]
  funext i
  change (2^N : ℕ) • e a i = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def multiple (hk : Killed N X) (x : X) : RingAt N →+ X :=
  ZMod.lift (2^N) ⟨{ toFun := fun k : ℤ => k • x
                     map_zero' := zero_smul _ _
                     map_add' := fun k l => add_smul k l x },
    by change ((↑((2:ℕ)^N)) : ℤ) • x = 0; rw [natCast_zsmul,hk]⟩

lemma multiple_apply (hk : Killed N X) (x : X) (k : ℤ) :
    multiple hk x (k : RingAt N) = k • x := ZMod.lift_coe ..

lemma multiple_nat (hk : Killed N X) (x : X) (k : ℕ) :
    multiple hk x (k : RingAt N) = k • x := by
  simpa only [Int.cast_natCast,natCast_zsmul] using multiple_apply hk x (k : ℤ)

theorem Free.lift (h : Free N A) (hk : Killed N X) (p : X →+ Y) (f : A →+ Y)
    (hf : ∀ a, ∃ x, p x = f a) : ∃ g : A →+ X, ∀ a, p (g a) = f a := by
  classical
  obtain ⟨I,fi,⟨e⟩⟩ := h
  let v : I → A := fun i => e.symm (Pi.single i 1)
  choose u hu using fun i => hf (v i)
  let b (i : I) := (Pi.evalAddMonoidHom (fun _ : I => RingAt N) i).comp e.toAddMonoidHom
  let g : A →+ X := ∑ i, (multiple hk (u i)).comp (b i)
  refine ⟨g,fun a => ?_⟩
  have he (i : I) :
      p (multiple hk (u i) (e a i)) = f (e.symm (Pi.single i (e a i))) := by
    obtain ⟨k,hk'⟩ := ZMod.intCast_surjective (e a i)
    rw [← hk',multiple_apply,map_zsmul,hu,← map_zsmul]
    unfold v
    have eq : (Pi.single i (k : RingAt N) : I → RingAt N) =
        k • (Pi.single i 1 : I → RingAt N) := by
      simpa only [zsmul_one] using!
        (map_zsmul (AddMonoidHom.single (fun _ : I => RingAt N) i) k 1)
    rw [← map_zsmul,eq]
  unfold g
  rw [AddMonoidHom.finsetSum_apply,map_sum]
  change (∑ i, p (multiple hk (u i) (e a i))) = f a
  simp_rw [he]
  rw [← map_sum,← map_sum,Finset.univ_sum_single,e.symm_apply_apply]

#print axioms Free.prod
#print axioms Free.power
#print axioms Free.killed
#print axioms Free.lift

end Graviterra.Hat.Arithmetic

end
end HatArithmeticFree

section HatArithmeticLoss

/-!
# Graviterra — denominator loss without a choice of normal form

In a group killed by 2^N, any subgroup D has a correction group H
of normalized length at most N/(h+1) times the codimension of D,
such that 2^h(x-z) belongs to D for a suitable z in H, for every x.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] [Finite A] {N : ℕ}

theorem gain (D : AddSubgroup A) (u : A) {k : ℕ}
    (ho : addOrderOf (QuotientAddGroup.mk' D u) = 2^k) :
    size A ↥(AddSubgroup.zmultiples u ⊔ D) - size A D =
      k * (Real.log 2 / Real.log (Nat.card A)) := by
  let q := QuotientAddGroup.mk' D
  let P := AddSubgroup.zmultiples u ⊔ D
  have e : (cosets P D).range = AddSubgroup.zmultiples (q u) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨a,ha,b,hb,hab⟩ := AddSubgroup.mem_sup.mp z.property
      obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m,?_⟩
      change m • q u = q z.val
      rw [← hab,map_add,map_zsmul,show q b = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr hb,add_zero]
    intro hx
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨⟨m • u,AddSubgroup.mem_sup_left
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨m,rfl⟩)⟩,map_zsmul q _ _⟩
  have he := size_cosets A P D
  rw [e,inf_eq_right.mpr (show D ≤ P from le_sup_right)] at he
  refine he.symm.trans ?_
  unfold size
  rw [Nat.card_zmultiples,ho,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_assoc]

variable [Nontrivial A]

theorem correction (hN : Killed N A) (h : ℕ) (D : AddSubgroup A) :
    ∃ H : AddSubgroup A, ((h:ℝ)+1) * size A H ≤ (N:ℝ) * (1 - size A D) ∧
      ∀ x : A, ∃ z ∈ H, (2^h : ℕ) • (x-z) ∈ D := by
  classical
  let : Finite (AddSubgroup A) := Finite.of_injective
    (fun M : AddSubgroup A => (M : Set A)) SetLike.coe_injective
  induction D using WellFoundedGT.induction with
  | ind D ih =>
    obtain ⟨u,k,_,ho,hk⟩ := longest hN D
    by_cases small : k ≤ h
    · refine ⟨⊥,?_,fun x => ⟨0,(⊥ : AddSubgroup A).zero_mem,?_⟩⟩
      · have he : size A ↥(⊥ : AddSubgroup A) = 0 := by simp [size]
        rw [he,mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((size_sub A D).trans_eq (size_self A)))
      rw [sub_zero]
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' D _ = _
      rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk x)).trans (pow_dvd_pow _ small)
    let E := AddSubgroup.zmultiples u ⊔ D
    have gt : D < E := by
      refine lt_of_le_of_ne le_sup_right ?_
      intro he
      have hu : u ∈ D := he.symm ▸ (show u ∈ E from AddSubgroup.mem_sup_left
        (AddSubgroup.mem_zmultiples _))
      have h0 : QuotientAddGroup.mk' D u = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hu
      rw [h0,addOrderOf_zero] at ho
      exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.ne_zero_of_lt (lt_of_not_ge small))).ne ho
    obtain ⟨H,hH,hx⟩ := ih E gt
    refine ⟨AddSubgroup.zmultiples u ⊔ H,?_,?_⟩
    · obtain ⟨j,hj,ho'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show addOrderOf (QuotientAddGroup.mk' H u) ∣ 2^N by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,hN,map_zero])
      have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
      have hk' : (h:ℝ)+1 ≤ k := by exact_mod_cast (lt_of_not_ge small : h < k)
      have h1 := mul_le_mul_of_nonneg_left hj' (show 0 ≤ (h:ℝ)+1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) N)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2)
        (div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (log_pos A).le)
      have he : size A E - size A D = _ := gain D u ho
      have hf := gain H u ho'
      rw [sub_eq_iff_eq_add.mp hf]
      rw [sub_eq_iff_eq_add.mp he] at hH
      linarith only [hH,h3]
    intro x
    obtain ⟨z,hz,hxz⟩ := hx x
    obtain ⟨w,hw,hwz⟩ := peel (le_of_not_ge small) ho (hk (x-z)) hxz
    exact ⟨w+z,AddSubgroup.mem_sup.mpr ⟨w,hw,z,hz,rfl⟩,by
      rw [add_comm w z,← sub_sub]; exact hwz⟩

#print axioms gain
#print axioms correction

end Graviterra.Hat.Arithmetic

end
end HatArithmeticLoss

section HatArithmeticFinite

/-!
# Graviterra — quantitative matrix lifting on a free dyadic stage

A relation of first-projection defect δ agrees, after scaling by a
power of two, with a matrix modulo an input error of size ≤ √δ. The
denominator kernel also has size ≤ √δ. All sizes are normalized logs.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N : ℕ}

def first (P : AddSubgroup (Bool → A)) : P →+ A :=
  (Pi.evalAddMonoidHom (fun _ : Bool => A) false).comp P.subtype

def second (P : AddSubgroup (Bool → A)) : P →+ A :=
  (Pi.evalAddMonoidHom (fun _ : Bool => A) true).comp P.subtype

def defect (P : AddSubgroup (Bool → A)) : ℝ := 1 - size A (first P).range

def scale (A : Type) [AddCommGroup A] (j : ℕ) : AddMonoid.End A :=
  ((2^j : ℕ) : AddMonoid.End A)

lemma scale_apply (j : ℕ) (a : A) : scale A j a = (2^j : ℕ) • a := rfl

theorem Free.torsion (f : Free N A) (j : ℕ) :
    Nat.card (scale A j).ker ^ N ≤ Nat.card A ^ j := by
  classical
  obtain ⟨I,fi,⟨e⟩⟩ := f
  let U := Finset.univ.filter (fun a : RingAt N => (2^j : ℕ) • a = 0)
  have hc : Nat.card U ≤ 2^j := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsAddCyclic.card_nsmul_eq_zero_le (by positivity)
  let g : (scale A j).ker → I → U := fun a i => ⟨e a i,by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have he : (2^j : ℕ) • e a.val = 0 := by
      rw [← map_nsmul,show (2^j : ℕ) • a.val = 0 from a.property,map_zero]
    exact congrFun he i⟩
  have hg : Function.Injective g :=
    fun a b h => Subtype.ext (e.injective (funext fun i => congrArg Subtype.val (congrFun h i)))
  refine (Nat.pow_le_pow_left (Nat.card_le_card_of_injective g hg) N).trans ?_
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fun,Nat.card_zmod]
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc _) _).trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  congr 1
  ac_rfl

variable [Finite A] [Nontrivial A]

theorem Free.scale_size (f : Free N A) (j : ℕ) :
    (N:ℝ) * size A (scale A j).ker ≤ j := by
  have hc : Nat.card (Fin N → (scale A j).ker) ≤ Nat.card (Fin j → A) := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
    exact f.torsion j
  have h := size_le A hc
  rw [size_pi,size_power] at h
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

lemma defect_nonneg (P : AddSubgroup (Bool → A)) : 0 ≤ defect P :=
  sub_nonneg.mpr ((size_sub A (first P).range).trans_eq (size_self A))

theorem Free.relation (f : Free N A) (hN : 0 < N) (P : AddSubgroup (Bool → A)) :
    ∃ (j : ℕ) (H : AddSubgroup A) (g : A →+ P),
      (j:ℝ) ≤ N * Real.sqrt (defect P) ∧
      size A (scale A j).ker ≤ Real.sqrt (defect P) ∧
      size A H ≤ Real.sqrt (defect P) ∧
      ∀ x, scale A j x - (g x).val false ∈ H := by
  let d := Real.sqrt (defect P)
  let j := ⌊(N:ℝ) * d⌋₊
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hj : (j:ℝ) ≤ N * d := Nat.floor_le (mul_nonneg hN'.le hd)
  have ht : (N:ℝ) * d < j + 1 := Nat.lt_floor_add_one _
  obtain ⟨H,hH,hs⟩ := correction f.killed j (first P).range
  have hH' : size A H ≤ d := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ) + 1)
    refine hH.trans ?_
    have e : defect P = d*d := (Real.mul_self_sqrt (defect_nonneg P)).symm
    change (N:ℝ) * defect P ≤ _
    rw [e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.le hd
  let p : P × H →+ A := (first P).comp (AddMonoidHom.fst P H) +
    H.subtype.comp (AddMonoidHom.snd P H)
  have hp (x : A) : ∃ y : P × H, p y = scale A j x := by
    obtain ⟨z,hz,hxz⟩ := hs x
    obtain ⟨w,hw⟩ := hxz
    refine ⟨(w,⟨_,H.nsmul_mem hz (2^j)⟩),?_⟩
    change first P w + (2^j : ℕ) • z = (2^j : ℕ) • x
    rw [hw,smul_sub,sub_add_cancel]
  have hk : Killed N (P × H) := by
    intro v
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (f.killed v.2.val))
    exact funext fun i => f.killed (v.1.val i)
  obtain ⟨r,hr⟩ := f.lift hk p (scale A j) hp
  refine ⟨j,H,(AddMonoidHom.fst P H).comp r,hj,
    le_of_mul_le_mul_left ((f.scale_size j).trans hj) hN',hH',fun x => ?_⟩
  erw [← hr]
  change (r x).1.val false + (r x).2.val - (r x).1.val false ∈ H
  rw [add_sub_cancel_left]
  exact (r x).2.property

#print axioms Free.torsion
#print axioms Free.scale_size
#print axioms Free.relation

end Graviterra.Hat.Arithmetic

end
end HatArithmeticFinite

section HatArithmeticOrder

/-!
# Graviterra — exact length of the kernel of a finite scalar

For a scalar on a free dyadic alphabet, its kernel occupies the fraction
v/N of the total length. The complementary power gives the matching
lower bound for the finite torsion estimate.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N : ℕ}

lemma scalar_kernel (hN : Killed N A) (a : ℤ) :
    (a : AddMonoid.End A).ker = (scale A (bits N a)).ker := by
  ext x
  change a • x = 0 ↔ ((2:ℕ)^bits N a) • x = 0
  have he (i : ℕ) : ((2:ℕ)^i) • x = ((2:ℤ)^i) • x := by
    rw [← natCast_zsmul x,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  constructor
  · intro ha
    obtain ⟨y,z,h⟩ := bits_bezout N a
    rw [h,add_smul,mul_comm a,mul_smul,ha,smul_zero,zero_add,mul_comm,mul_smul,
      ← he,hN,smul_zero]
  intro hx
  obtain ⟨b,hb⟩ := bits_dvd N a
  rw [hb,mul_comm,mul_smul,hx,smul_zero]

variable [Finite A] [Nontrivial A]

theorem Free.scale_exact (f : Free N A) {j : ℕ} (hj : j ≤ N) :
    (N:ℝ) * size A (scale A j).ker = j := by
  have h : (scale A j).range ≤ (scale A (N-j)).ker := by
    rintro _ ⟨x,rfl⟩
    erw [AddMonoidHom.mem_ker,scale_apply,scale_apply,← mul_smul,← pow_add,
      Nat.sub_add_cancel hj,f.killed]
  have h₁ : size A (scale A j).range ≤ size A (scale A (N-j)).ker :=
    size_le A (Nat.card_le_card_of_injective _ (Set.inclusion_injective
      (show ((scale A j).range : Set A) ⊆ (scale A (N-j)).ker from h)))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N)).trans (f.scale_size (N-j))
  rw [Nat.cast_sub hj] at h₂
  have h₃ := size_map A (scale A j)
  rw [size_self] at h₃
  refine le_antisymm (f.scale_size _) ?_
  linarith only [h₂,congrArg (fun z => (N:ℝ) * z) h₃]

def truncated (N : ℕ) (a : ℤ) := (bits N a : ℝ) / N

theorem Free.scalar_exact (f : Free N A) (hn : 0 < N) (a : ℤ) :
    size A (a : AddMonoid.End A).ker = truncated N a := by
  rw [scalar_kernel f.killed]
  unfold truncated
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'),mul_comm]
  exact f.scale_exact (bits_le _ _)

theorem truncated_mul (hn : 0 < N) (a b : ℤ) :
    truncated N (a*b) = min 1 (truncated N a + truncated N b) := by
  unfold truncated
  rw [bits_mul,Nat.cast_min,Nat.cast_add,← min_div_div_right (Nat.cast_nonneg N),
    div_self (Nat.cast_ne_zero.mpr hn.ne'),add_div]

theorem truncated_add (N : ℕ) (a b : ℤ) :
    min (truncated N a) (truncated N b) ≤ truncated N (a+b) := by
  unfold truncated
  rw [min_div_div_right (Nat.cast_nonneg N),← Nat.cast_min]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bits_add N a b)) (Nat.cast_nonneg _)

#print axioms scalar_kernel
#print axioms Free.scale_exact
#print axioms Free.scalar_exact
#print axioms truncated_mul
#print axioms truncated_add

end Graviterra.Hat.Arithmetic

end
end HatArithmeticOrder

section HatArithmeticDirection

/-!
# Graviterra — an exact dyadic coordinate direction for each vector

A vector x of a free dyadic stage has a factorization x = 2^k y and
an additive functional taking x to 2^k. Only the smallest valuation of
a coordinate is needed. There is no basis completion.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N : ℕ}

theorem cyclic_direction (x : RingAt N) :
    ∃ k ≤ N, ∃ (y : RingAt N) (z : ℤ),
      x = (2^k : ℕ) • y ∧ z • x = ↑((2:ℕ)^k) := by
  obtain ⟨k,hk,hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right x.val (2^N))
  obtain ⟨w,hw⟩ := (show (2:ℕ)^k ∣ x.val from hg ▸ Nat.gcd_dvd_left x.val (2^N))
  refine ⟨k,hk,(w : RingAt N),Nat.gcdA x.val (2^N),?_,?_⟩
  · rw [nsmul_eq_mul,← Nat.cast_mul,← hw,ZMod.natCast_zmod_val]
  have he := congrArg (fun a : ℤ => (a : RingAt N)) (Nat.gcd_eq_gcd_ab x.val (2^N))

  rw [hg,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero] at he
  rw [zsmul_eq_mul,mul_comm]
  exact he.symm

theorem Free.direction (f : Free N A) (x : A) :
    ∃ k ≤ N, ∃ (y : A) (p : A →+ RingAt N),
      x = (2^k : ℕ) • y ∧ p x = ↑((2:ℕ)^k) := by
  classical
  obtain ⟨I,fi,⟨e⟩⟩ := f
  cases isEmpty_or_nonempty I with
  | inl hi =>
    refine ⟨N,le_rfl,0,0,e.injective (funext fun i => isEmptyElim i),?_⟩
    exact (ZMod.natCast_self _).symm
  | inr hi =>
    choose k hk y z hx hz using fun i => cyclic_direction (e x i)
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ k Finset.univ_nonempty
    let v := fun j => (2^(k j-k i) : ℕ) • y j
    let p := (Pi.evalAddMonoidHom (fun _ : I => RingAt N) i).comp e.toAddMonoidHom
    refine ⟨k i,hk i,e.symm v,z i • p,?_,hz i⟩
    apply e.injective
    rw [map_nsmul,e.apply_symm_apply]
    funext j
    change e x j = (2^(k i) : ℕ) • (2^(k j-k i) : ℕ) • y j
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le (hi j (Finset.mem_univ _)),hx]

#print axioms cyclic_direction
#print axioms Free.direction

end Graviterra.Hat.Arithmetic

end
end HatArithmeticDirection

section HatArithmeticCommutator

/-!
# Graviterra — a rank-one test for the commutator at a fixed vector

For x = 2^k y with a coordinate functional p taking value 2^k at x,
test the commutator against all rank-one maps v ↦ p(v) z. Varying z
produces the full image of 2^k (B - b) for one scalar b. The loss is
bounded by the size of the 2^k-torsion subgroup.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A X Y : Type} [AddCommGroup A] [AddCommGroup X] [AddCommGroup Y] {N : ℕ}

lemma cardinal (f : X →+ Y) :
    Nat.card X = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

def comm (B C : AddMonoid.End A) := B*C-C*B

def atVector (B : AddMonoid.End A) (x : A) : AddMonoid.End A →+ A where
  toFun C := comm B C x
  map_zero' := by simp [comm]
  map_add' C D := by simp [comm,mul_add,add_mul,add_sub_add_comm]; rfl

def discrepancy (B : AddMonoid.End A) (a : ℤ) :=
  Nat.card (B - (a : AddMonoid.End A)).range

def Best (B : AddMonoid.End A) (a : ℤ) : Prop :=
  ∀ b : ℤ, discrepancy B a ≤ discrepancy B b

theorem best_exists (B : AddMonoid.End A) : ∃ a, Best B a := by
  classical
  have h : ∃ m : ℕ, ∃ a, discrepancy B a = m := ⟨_,0,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec h
  exact ⟨a,fun b => ha.trans_le (Nat.find_min' h ⟨b,rfl⟩)⟩

theorem test_column (f : Free N A) (B : AddMonoid.End A)
    {x y : A} {k : ℕ} (hx : x = (2^k : ℕ) • y)
    (p : A →+ RingAt N) (hp : p x = ↑((2:ℕ)^k)) :
    ∃ b : ℤ, ∀ z : A, (2^k : ℕ) • (B - (b : AddMonoid.End A)) z ∈
      (atVector B x).range := by
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (p (B y))
  refine ⟨b,fun z => ⟨(multiple f.killed z).comp p,?_⟩⟩
  have hB : B x = (2^k : ℕ) • B y := by rw [hx,map_nsmul]
  change B (multiple f.killed z (p x)) - multiple f.killed z (p (B x)) =
    (2^k : ℕ) • (B z - b • z)
  rw [hp,multiple_nat,hB,map_nsmul p,← hb,map_nsmul,map_nsmul,multiple_apply,smul_sub]

lemma card_bound [Finite A] (L D : AddMonoid.End A) (P : AddSubgroup A)
    (hp : ∀ x, D (L x) ∈ P) :
    Nat.card L.range ≤ Nat.card D.ker * Nat.card P := by
  let g := D.comp L.range.subtype
  have hker : Nat.card g.ker ≤ Nat.card D.ker :=
    Nat.card_le_card_of_injective (fun x : g.ker => (⟨x.val.val,x.property⟩ : D.ker))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : D.ker => z.val) h)))
  have hle : g.range ≤ P := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := x.property
    change D x.val ∈ P
    rw [← hy]
    exact hp _
  have hr := Nat.card_le_card_of_injective _ (Set.inclusion_injective (show
    (g.range : Set A) ⊆ (P : Set A) from hle))
  rw [cardinal g,mul_comm]
  exact Nat.mul_le_mul hker hr

theorem vector_test [Finite A] (f : Free N A) (B : AddMonoid.End A)
    {a : ℤ} (ha : Best B a) (x : A) :
    ∃ k : Fin (N+1), x ∈ ((2^k.val : ℕ) : AddMonoid.End A).range ∧
      discrepancy B a ≤ Nat.card ((2^k.val : ℕ) : AddMonoid.End A).ker *
        Nat.card (atVector B x).range := by
  obtain ⟨k,hk,y,p,hx,hp⟩ := f.direction x
  obtain ⟨b,hb⟩ := test_column f B hx p hp
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,⟨y,hx.symm⟩,(ha b).trans ?_⟩
  exact card_bound (B - (b : AddMonoid.End A)) ((2^k : ℕ) : AddMonoid.End A)
    (atVector B x).range hb

#print axioms best_exists
#print axioms test_column
#print axioms vector_test

end Graviterra.Hat.Arithmetic

end
end HatArithmeticCommutator

section HatArithmeticCount

/-!
# Graviterra — finite commutator counting

Double count pairs (C,x) with [B,C]x = 0. The fixed-vector cost for
divisibility by 2^k is at most the size of the 2^k-torsion subgroup.
The vectors charged to this k are in the image of 2^k, so all costs
for that k sum to at most the size of the alphabet.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open scoped Classical

variable {A : Type} [AddCommGroup A] {N : ℕ}

theorem finite_ends (A : Type) [AddCommGroup A] [Finite A] : Finite (AddMonoid.End A) :=
  Finite.of_injective (fun f : AddMonoid.End A => (f : A → A))
    (fun _ _ h => AddMonoidHom.ext (congrFun h))

def countOn (P : AddSubgroup A) (n : ℕ) (x : A) := if x ∈ P then n else 0

lemma sum_on [Fintype A] (P : AddSubgroup A) (n : ℕ) :
    (∑ x : A, countOn P n x) = Nat.card P * n := by
  unfold countOn
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

variable [Fintype A] [Fintype (AddMonoid.End A)]

theorem exchange_count (B : AddMonoid.End A) :
    (∑ C, Nat.card (comm B C).ker) = ∑ x, Nat.card (atVector B x).ker := by
  calc
    (∑ C, Nat.card (comm B C).ker) =
        ∑ C, ∑ x : A, countOn (comm B C).ker 1 x := by
          simp_rw [sum_on,mul_one]
    _ = ∑ x, ∑ C : AddMonoid.End A, countOn (atVector B x).ker 1 C := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun C _ => ?_
      unfold countOn
      split_ifs with hx hC hC
      · rfl
      · exact (hC hx).elim
      · exact (hx hC).elim
      · rfl
    _ = _ := by simp_rw [sum_on,mul_one]

theorem collision (f : Free N A) (B : AddMonoid.End A) {a : ℤ} (ha : Best B a) :
    discrepancy B a * (∑ C, Nat.card (comm B C).ker) ≤
      (N+1) * Nat.card A * Nat.card (AddMonoid.End A) := by
  let D : Fin (N+1) → AddMonoid.End A := fun k => ((2^k.val : ℕ) : AddMonoid.End A)
  let w (k : Fin (N+1)) := Nat.card (D k).ker * Nat.card (AddMonoid.End A)
  rw [exchange_count,Finset.mul_sum]
  calc
    _ ≤ ∑ x : A, ∑ k, countOn (D k).range (w k) x := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨k,hx,hk⟩ := vector_test f B ha x
      refine (Nat.mul_le_mul_right _ hk).trans ?_
      have he : (Nat.card (D k).ker * Nat.card (atVector B x).range) *
          Nat.card (atVector B x).ker = w k := by
        rw [mul_assoc,← cardinal]
      rw [he]
      have hl := Finset.single_le_sum (f := fun j => countOn (D j).range (w j) x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have he' : countOn (D k).range (w k) x = w k := ite_eq_left hx
      exact he'.symm.trans_le hl
    _ = _ := by
      rw [Finset.sum_comm]
      have hx (k : Fin (N+1)) :
          (∑ x : A, countOn (D k).range (w k) x) =
            Nat.card A * Nat.card (AddMonoid.End A) := by
        rw [sum_on]
        unfold w
        erw [← mul_assoc,← cardinal]
      simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem witness (f : Free N A) (B : AddMonoid.End A) {a : ℤ} (ha : Best B a) :
    ∃ C, discrepancy B a ≤ (N+1) * Nat.card (comm B C).range := by
  by_contra! h
  have he (C : AddMonoid.End A) :
      (N+1) * Nat.card A < discrepancy B a * Nat.card (comm B C).ker := by
    rw [cardinal (comm B C),← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (h C) Nat.card_pos
  have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun C _ => he C)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum,
    ← Nat.card_eq_fintype_card,mul_comm] at hl
  exact (collision f B ha).not_gt hl

#print axioms exchange_count
#print axioms collision
#print axioms witness

end Graviterra.Hat.Arithmetic

end
end HatArithmeticCount

section HatArithmeticMean

/-!
# Graviterra — the arithmetic mean bound for commutator lengths

The collision count gives the full expected log-image inequality with
additive error log (N+1). We sum log t ≤ t - 1 after normalizing by the
upper bound for the mean kernel size.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Real

lemma log_step {μ r k u t : ℝ} (hm : 0 < μ) (hr : 0 < r) (hk : 0 < k)
    (hu : 0 < u) (ht : 0 < t) (he : u = r*k) :
    t*u * (log μ - log r - log t + 1) ≤ μ*k := by
  have hd := mul_pos ht hu
  have hp := mul_pos hm hk
  have h := Real.log_le_sub_one_of_pos (div_pos hp hd)
  rw [Real.log_div hp.ne' hd.ne',Real.log_mul hm.ne' hk.ne',
    Real.log_mul ht.ne' hu.ne',he,Real.log_mul hr.ne' hk.ne'] at h
  rw [he,mul_comm (t*(r*k)),← le_div_iff₀ (by positivity)]
  linarith only [h]

variable {A : Type} [AddCommGroup A] {N : ℕ}

theorem expected_log [Fintype A] [Fintype (AddMonoid.End A)] (f : Free N A)
    (B : AddMonoid.End A) {a : ℤ} (ha : Best B a) :
    log (discrepancy B a) ≤
      (∑ C, log (Nat.card (comm B C).range)) / (Nat.card (AddMonoid.End A) : ℝ) +
        log ((N : ℝ)+1) := by
  let m : ℝ := discrepancy B a
  let r : AddMonoid.End A → ℝ := fun C => Nat.card (comm B C).range
  let k : AddMonoid.End A → ℝ := fun C => Nat.card (comm B C).ker
  let u : ℝ := Nat.card A
  let t : ℝ := (N : ℝ)+1
  let s : ℝ := Nat.card (AddMonoid.End A)
  have pos (X : Type) [Finite X] [Nonempty X] : (0 : ℝ) < Nat.card X := by
    exact_mod_cast (Nat.card_pos (α := X))
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 < u := pos A
  have hs : 0 < s := pos _
  have hb (C : AddMonoid.End A) :
      t*u * (log m - log (r C) - log t + 1) ≤ m*k C := by
    refine log_step (pos _) (pos _) (pos _) hu ht ?_
    unfold u r k
    exact_mod_cast cardinal (comm B C)
  have hc : m * (∑ C, k C) ≤ t*u*s := by
    unfold m k t u s
    exact_mod_cast collision f B ha
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun C _ => hb C)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hm
  have hl := le_of_mul_le_mul_left (hm.trans hc) (mul_pos ht hu)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at hl
  change s * log m - (∑ C, log (r C)) - s * log t + s * 1 ≤ s at hl
  change log m ≤ (∑ C, log (r C)) / s + log t
  rw [← sub_le_iff_le_add,le_div_iff₀ hs]
  linarith only [hl]

#print axioms log_step
#print axioms expected_log

end Graviterra.Hat.Arithmetic

end
end HatArithmeticMean

section HatArithmeticGraph

/-!
# Graviterra — exact denominator clearing for all arithmetic graphs

No lift of a vector-space basis of the quotient is required. On each
finite stage use the square-root bound for the first projection of a graph.
The denominator is a central integral sequence, invertible in the quotient.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Set Filter
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

structure Dyadic (S : System) (N : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < N n
  free : ∀ n, Free (N n) (S.V n)

def HasGraph (T : Space S → Space S) : Prop := Named {u : Bool → Space S | T (u false) = u true}

def Slow (S : System) (N j : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (j n : ℝ) / (N n : ℝ)) (along S) (𝓝 0)

def powers (S : System) (j : ℕ → ℕ) : Operators S := fun n => scale (S.V n) (j n)

def digits (j : ℕ → ℕ) : ℕ → ℤ := fun n => ↑((2:ℕ)^(j n))

lemma power_eq (S : System) (j : ℕ → ℕ) :
    liftEnd S (powers S j) = scalarSeq S (digits j) := by
  change _ = liftEnd S (fun n => ((digits j n : ℤ) : AddMonoid.End (S.V n)))
  unfold digits powers scale
  simp only [Int.cast_natCast]

def firstEquiv (P : Label S Bool) (n : ℕ) :
    push (reindex S (fun _ : Unit => false)) P n ≃ (first (P n)).range where
  toFun x := ⟨x.val (),by
    obtain ⟨z,hz,he⟩ := x.property
    exact ⟨⟨z,hz⟩,congrFun he ()⟩⟩
  invFun x := ⟨fun _ => x.val,by
    obtain ⟨z,hz⟩ := x.property
    exact ⟨z.val,z.property,funext fun _ => hz⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem defect_limit (P : Label S Bool) {T : Space S → Space S}
    (h : hat P = {u | T (u false) = u true}) :
    Tendsto (fun n => defect (P n)) (along S) (𝓝 0) := by
  let p := fun _ : Unit => false
  let Q := push (reindex S p) P
  have he : hat Q = hat (⊤ : Label S Unit) := by
    unfold Q
    rw [hat_top,hat_push _ (reindex_ok S p),h]
    apply eq_univ_of_forall
    intro u
    exact ⟨fun i => cond i (T (u ())) (u ()),rfl,rfl⟩
  have hd : dim Q = 1 := by rw [dim_eq_hat he,dim_top]; simp
  have ht : Tendsto (fun n => size (S.V n) (first (P n)).range) (along S) (𝓝 1) := by
    rw [← hd]
    exact (dim_tendsto Q).congr fun n => size_congr _ (firstEquiv P n)
  simpa only [defect,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub ht

theorem slow_bijective (d : Dyadic S N) {j : ℕ → ℕ} (hj : Slow S N j) :
    Function.Bijective (scalarSeq S (digits j)) := by
  rw [← power_eq]
  apply liftEnd_bijective
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
    (fun _ => size_nonneg _ _) (fun n => ?_)
  have hp : 0 < (N n:ℝ) := by exact_mod_cast d.pos n
  rw [le_div_iff₀ hp,mul_comm]
  exact (d.free n).scale_size _

theorem clear (d : Dyadic S N) {T : Space S → Space S} (ht : HasGraph T) :
    ∃ (j : ℕ → ℕ) (B : Operators S), Slow S N j ∧
      ∀ x, scalarSeq S (digits j) (T x) = liftEnd S B x := by
  obtain ⟨P,hP⟩ := ht
  have he : Tendsto (fun n => Real.sqrt (defect (P n))) (along S) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (defect_limit P hP).sqrt
  choose j H g hg using fun n => (d.free n).relation (d.pos n) (P n)
  have hj : Slow S N j := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
    have hp : 0 < (N n:ℝ) := by exact_mod_cast d.pos n
    rw [div_le_iff₀ hp,mul_comm]
    exact (hg n).1
  have hH : Tendsto (fun n => size (S.V n) (H n)) (along S) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => size_nonneg _ _) (fun n => (hg n).2.2.1)
  let B : Operators S := fun n => (second (P n)).comp (g n)
  refine ⟨j,B,hj,fun x => ?_⟩
  rw [scalarSeq_commute S _ (T := T) (show HasGraph T from ⟨P,hP⟩),← power_eq]
  obtain ⟨f,rfl⟩ := onto S x
  let z : Bundle S Bool := fun n w => (g n (f n w)).val
  have hz : vector S Bool z ∈ hat P := ⟨z,fun n w => (g n (f n w)).property,rfl⟩
  rw [hP] at hz
  have eq : liftEnd S (powers S j) (realize S f) = vector S Bool z false := by
    let r : Raw S := fun n w => scale (S.V n) (j n) (f n w) - z n w false
    let v : ∀ n, Ω S n → H n := fun n w => ⟨r n w,(hg n).2.2.2 (f n w)⟩
    have hr : Tiny S r := (tiny_range S v hH).observe fun _ _ _ h => congrArg Subtype.val h
    exact (realizes_eq S (fun n w => powers S j n (f n w)) (fun n w => z n w false)).mpr hr
  rw [eq]
  exact hz

theorem graph_iff (d : Dyadic S N) (T : Space S → Space S) :
    HasGraph T ↔ ∃ (j : ℕ → ℕ) (B : Operators S), Slow S N j ∧
      ∀ x, scalarSeq S (digits j) (T x) = liftEnd S B x := by
  refine ⟨clear d,?_⟩
  rintro ⟨j,B,hj,h⟩
  have e : {u : Bool → Space S | T (u false) = u true} =
      {u | liftEnd S B (u false) = liftEnd S (powers S j) (u true)} := by
    ext u
    rw [mem_ofPred_eq,mem_ofPred_eq,← h,power_eq]
    exact (slow_bijective d hj).1.eq_iff.symm
  unfold HasGraph
  rw [e]
  exact named_equation S _ _

#print axioms defect_limit
#print axioms slow_bijective
#print axioms clear
#print axioms graph_iff

end Graviterra.Hat.Arithmetic

end
end HatArithmeticGraph
