module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Abel
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part25

@[expose] public section

section ProbeLayers

/-!
# Graviterra — the exact dyadic loss bound for any finite homomorphism

If the image of f is killed by 2^N, multiplication by 2^k leaves
at most (N-k)/N of its logarithmic length. The successive losses
are nonincreasing, by the inclusion of the order-two kernels.
Neither the source nor the target needs to be a free module.
-/

noncomputable section
namespace Graviterra.Probe.Layers

open Hat

variable (E : Type)
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (f : A →+ B)

def times (j : ℕ) : A →+ B := (2^j : ℕ) • f

lemma times_apply (j : ℕ) (x : A) : times f j x = (2^j : ℕ) • f x := rfl

def doubleOn (j : ℕ) : (times f j).range →+ B :=
  (2 : ℕ) • (times f j).range.subtype

lemma next (j : ℕ) : (doubleOn f j).range = (times f (j+1)).range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := x.property
    refine ⟨z,?_⟩
    change times f (j+1) z = (2:ℕ) • x.val
    rw [← hz,times_apply,times_apply,pow_succ',mul_smul]
  rintro ⟨z,rfl⟩
  refine ⟨⟨_,z,rfl⟩,?_⟩
  change (2:ℕ) • times f j z = times f (j+1) z
  rw [times_apply,times_apply,pow_succ',mul_smul]

lemma nested : Antitone fun j => (times f j).range := by
  apply antitone_nat_of_succ_le
  intro j
  rw [← next]
  rintro _ ⟨x,rfl⟩
  exact (times f j).range.nsmul_mem x.property 2

def loss (j : ℕ) : ℝ := size E (doubleOn f j).ker

theorem loss_decreases [Finite B] [Finite E] [Nontrivial E] : Antitone (loss E f) := by
  intro i j hij
  let g : (doubleOn f j).ker → (doubleOn f i).ker :=
    fun x => ⟨⟨x.val.val,nested f hij x.val.property⟩,x.property⟩
  apply size_le E
  apply Nat.card_le_card_of_injective g
  exact fun x y h => Subtype.ext (Subtype.ext
    (congrArg (fun z : (doubleOn f i).ker => z.val.val) h))

def length (j : ℕ) : ℝ := size E (times f j).range

lemma step [Finite B] (j : ℕ) : length E f j = length E f (j+1) + loss E f j := by
  have e := size_map E (doubleOn f j)
  rwa [next] at e

lemma support_line [Finite B] [Finite E] [Nontrivial E] (k j : ℕ) :
    length E f k + (k:ℝ) * loss E f k ≤ length E f j + (j:ℝ) * loss E f k := by
  rcases le_total k j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      rw [Nat.cast_succ]
      linarith only [ih,step E f j,loss_decreases E f h]
  have aux (i : ℕ) (hji : j ≤ i) (hik : i ≤ k) :
      length E f i + (i:ℝ) * loss E f k ≤ length E f j + (j:ℝ) * loss E f k := by
    induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i hji ih =>
      have h' := (Nat.le_succ i).trans hik
      rw [Nat.cast_succ]
      linarith only [ih h',step E f i,loss_decreases E f h']
  exact aux k h le_rfl

lemma empty {N : ℕ} (h : ∀ a, (2^N : ℕ) • f a = 0) : length E f N = 0 := by
  have z : times f N = 0 := AddMonoidHom.ext h
  have hr : (times f N).range = ⊥ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact h x
    intro hy
    exact ⟨0,by rw [z]; exact (show y = 0 from hy).symm⟩
  unfold length size
  rw [hr,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
  simp

theorem contraction [Finite B] [Finite E] [Nontrivial E] {N k : ℕ}
    (h : ∀ a, (2^N : ℕ) • f a = 0) (hk : k ≤ N) :
    (N:ℝ) * size E (times f k).range ≤ ((N:ℝ)-k) * size E f.range := by
  have a := support_line E f k 0
  have b := support_line E f k N
  have e : length E f 0 = size E f.range := by simp [length,times]
  rw [e,Nat.cast_zero,zero_mul,add_zero] at a
  rw [empty E f h,zero_add] at b
  have hn : 0 ≤ (N:ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  change (N:ℝ) * length E f k ≤ _
  linarith only [mul_le_mul_of_nonneg_left a hn,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)]

#print axioms loss_decreases
#print axioms support_line
#print axioms contraction

end Graviterra.Probe.Layers

end
end ProbeLayers

section ProbeFinite

/-!
# Graviterra — finite separation upper bound for every probe

For injected images under endomorphisms differing by a multiple of
2^k, the symmetric distance is at most 1-k/N at depth N. This holds
for every subgroup of a finite abelian group killed by 2^N. The
uncorrected comparison into the quotient has both domain and codomain
length bounds. A single application of dyadic contraction then suffices.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage

open Hat Function Layers

variable {E : Type} [AddCommGroup E] (P Q : AddSubgroup E)
  {A B C : AddMonoid.End E} {k N : ℕ}

def gap : ℝ := size E P + size E Q - 2 * size E ↥(P ⊓ Q)

lemma map_size (h : Injective A) : size E (P.map A) = size E P := by
  let f : P → P.map A := fun x => ⟨A x,x,x.property,rfl⟩
  apply Eq.symm
  apply size_congr E
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

lemma comparison (h : ∀ x, A x = B x + (2^k : ℕ) • C x) :
    (cosets (P.map A) (P.map B)).range =
      (times (((QuotientAddGroup.mk' (P.map B)).comp C).comp P.subtype) k).range := by
  let q := QuotientAddGroup.mk' (P.map B)
  have e (x : P) : q (A x) = (2^k : ℕ) • q (C x) := by
    have hz : q (B x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,x.property,rfl⟩
    rw [h,map_add,hz,zero_add,map_nsmul]
  ext y
  constructor
  · rintro ⟨⟨_,x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,(e ⟨x,hx⟩).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨_,x,x.property,rfl⟩,e x⟩

variable [Finite E] [Nontrivial E]

lemma quotient_length :
    size E (E ⧸ P) + size E P = 1 := by
  rw [← size_prod,← size_self E]
  unfold size
  rw [Nat.card_prod,← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P]

theorem upper (hN : 0 < N) (kN : k ≤ N) (killed : ∀ x : E, (2^N : ℕ) • x = 0)
    (ha : Injective A) (hb : Injective B) (h : ∀ x, A x = B x + (2^k : ℕ) • C x) :
    gap (P.map A) (P.map B) ≤ 1 - (k:ℝ)/N := by
  let R := ((QuotientAddGroup.mk' (P.map B)).comp C).comp P.subtype
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ : size E R.range ≤ size E P := by
    rw [size_map E R]
    exact le_add_of_nonneg_right (size_nonneg _ _)
  have h₂ : size E R.range + size E P ≤ 1 := by
    have q := quotient_length (P.map B)
    rw [map_size P hb] at q
    exact (add_le_add_left (size_sub E R.range) _).trans_eq q
  have hh : 2 * size E R.range ≤ 1 := by linarith only [h₁,h₂]
  have hz (x : P) : (2^N : ℕ) • R x = 0 := by
    rw [← map_nsmul R,show (2^N : ℕ) • x = 0 from Subtype.ext (killed x),map_zero]
  have b := contraction E R hz kN
  have g := size_cosets E (P.map A) (P.map B)
  rw [comparison P h] at g
  have e : gap (P.map A) (P.map B) = 2 * size E (times R k).range := by
    unfold gap
    unfold R
    rw [g,map_size P ha,map_size P hb]
    ring
  rw [e]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hn.ne']
  linarith only [b,mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (N:ℝ) - k from sub_nonneg.mpr (Nat.cast_le.mpr kN))]

#print axioms map_size
#print axioms comparison
#print axioms quotient_length
#print axioms upper

end Graviterra.Probe.FiniteStage

end
end ProbeFinite

section ProbeStages

/-!
# Graviterra — the universal finite bound for repeated tensor shears

The proof uses the actual action on the exterior tensor space of each
frame. For any two integer exponents a and b, if 2^k divides 2(a-b)
and k ≤ N, every probe moves by at most 1-k/N. This includes probes
coupling different frames and probes chosen afresh at every depth.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage

open Shear Function

section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  {A B : AddMonoid.End V} {C D : AddMonoid.End W} {d b c : ℤ}

def Divided (d : ℤ) (A B : AddMonoid.End V) :=
  ∃ H : AddMonoid.End V, ∀ x, A x = B x + d • H x

lemma Divided.diagonal (h : Divided d A B) (i : Divided d C D) :
    Divided d (diag A C) (diag B D) := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨S,hs⟩ := i
  exact ⟨diag R S,fun x => Prod.ext (hr x.1) (hs x.2)⟩

lemma Divided.plane (h : Divided d A B) (e : d ∣ b - c) :
    Divided d (step A 1 b) (step B 1 c) := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨t,ht⟩ := e
  have w : b = c + d*t := (sub_eq_iff_eq_add.mp ht).trans (add_comm ..)
  refine ⟨pair R (t • A + c • R),fun z => Prod.ext (hr z.1) ?_⟩
  change (1:ℤ) • A z.2 + b • A z.1 = (1:ℤ) • B z.2 + c • B z.1 +
    d • (R z.2 + (t • A z.1 + c • R z.1))
  have e' : c • A z.1 = c • B z.1 + d • c • R z.1 := by
    rw [hr z.1,smul_add,smul_comm c d]
  rw [one_smul,one_smul,hr z.2,w,add_smul,mul_smul,e',smul_add d,smul_add d]
  abel

lemma Divided.extend (h : Divided d A B) (e : d ∣ b - c) :
    Divided d (affineSlot A 1 b) (affineSlot B 1 c) := by
  have u := (h.plane (show d ∣ (0:ℤ)-0 by simp)).diagonal (h.plane e)
  exact u.diagonal u

theorem divided (N m : ℕ) (e : d ∣ b - c) :
    Divided d (T N 1 b m) (T N 1 c m) := by
  induction m with
  | zero =>
    refine ⟨0,fun x => ?_⟩
    change x = x + d • (0 : Stage N 0)
    rw [smul_zero,add_zero]
  | succ _ ih => exact ih.extend e

end

lemma annihilated (N m : ℕ) : ∀ x : Stage N m, (2^N : ℕ) • x = 0 := by
  induction m with
  | zero =>
    change ∀ x : ZMod (2^N), (2^N : ℕ) • x = 0
    intro x
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  | succ m ih =>
    have e (x : Stage N m × Stage N m) : (2^N : ℕ) • x = 0 := Prod.ext (ih _) (ih _)
    have h (x : Half (Stage N m)) : (2^N : ℕ) • x = 0 := Prod.ext (e _) (e _)
    exact fun x => Prod.ext (h x.1) (h x.2)

variable (I : Type) (N m : ℕ)

def translate (a : ℤ) := repeatFrame I (T N 1 (a*2) m)

theorem powers (a : ℕ) :
    translate I N m a = (repeatFrame I (U N m))^a := by
  rw [← T_U,← map_pow,T_power]
  rfl

theorem translate_add (a b : ℤ) :
    translate I N m a * translate I N m b = translate I N m (a+b) := by
  unfold translate
  rw [← map_mul,T_mul,one_mul,one_mul,add_mul]

theorem translate_zero : translate I N m 0 = 1 := by
  unfold translate
  rw [zero_mul,T_one,map_one]

theorem translate_bij (a : ℤ) : Bijective (translate I N m a) := by
  have inv (b : ℤ) : LeftInverse (translate I N m (-b)) (translate I N m b) := by
    intro x
    change (translate I N m (-b) * translate I N m b) x = x
    rw [translate_add,neg_add_cancel,translate_zero]
    rfl
  refine ⟨(inv a).injective,?_⟩
  have h := (inv (-a)).surjective
  rwa [neg_neg] at h

variable {I N m} [Finite I] [Nonempty I]

theorem arbitrary_probe (P : AddSubgroup (I → Stage N m)) (a b : ℤ)
    (hN : 0 < N) {k : ℕ} (hk : k ≤ N) (h : (2:ℤ)^k ∣ 2*(a-b)) :
    gap (P.map (translate I N m a)) (P.map (translate I N m b)) ≤ 1 - (k:ℝ)/N := by
  let : Nontrivial (Stage N m) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [card_stage]
    exact one_lt_pow₀ (by decide) (by positivity)
  have e : (2:ℤ)^k ∣ a*2 - b*2 := by rwa [← sub_mul,mul_comm (a-b)]
  obtain ⟨C,hc⟩ := divided N m e
  refine upper P (C := repeatFrame I C) hN hk
    (fun _ => funext fun _ => annihilated N m _)
    (translate_bij I N m a).1 (translate_bij I N m b).1 ?_
  intro x
  funext i
  change T N 1 (a*2) m (x i) =
    T N 1 (b*2) m (x i) + (2^k : ℕ) • C (x i)
  rw [hc,← natCast_zsmul (C (x i)) (2^k)]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

#print axioms divided
#print axioms annihilated
#print axioms powers
#print axioms translate_add
#print axioms translate_bij
#print axioms arbitrary_probe

end Graviterra.Probe.FiniteStage

end
end ProbeStages

section ProbePacking

/-!
# Graviterra — finite packing bound for one observation

At required distance δ, a family of integer powers of the tensor
shear distinguished by any one probe injects into the residue classes
modulo 2^floor(N(1-δ)). The bound holds at every positive depth.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage
open Shear Function

variable {I J : Type} [Finite I] [Nonempty I] {N m : ℕ}
  (P : AddSubgroup (I → Stage N m)) (a : J → ℤ) (hN : 0 < N)
  {δ : ℝ} (h : 0 < δ) (h' : δ ≤ 1)
  (sep : ∀ i j, i ≠ j →
    δ ≤ gap (P.map (translate I N m (a i))) (P.map (translate I N m (a j))))

include P hN h h' sep

theorem residues :
    Injective (fun i => (a i : ZMod (2^⌊(N:ℝ)*(1-δ)⌋₊))) := by
  let u := ⌊(N:ℝ)*(1-δ)⌋₊
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hu : u + 1 ≤ N := by
    apply Nat.succ_le_of_lt
    have he : (u:ℝ) ≤ N*(1-δ) := Nat.floor_le (mul_nonneg hn.le (sub_nonneg.mpr h'))
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith only [he,mul_pos hn h]
  intro i j eq
  by_contra ne
  have e := (ZMod.intCast_eq_intCast_iff_dvd_sub (a j) (a i) (2^u)).mp eq.symm
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  have hd : (2:ℤ)^(u+1) ∣ 2*(a i-a j) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ e
  have he := (sep i j ne).trans (arbitrary_probe P (a i) (a j) hN hu hd)
  have hfloor : (N:ℝ)*(1-δ) < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have he' : ((u+1:ℕ):ℝ)/N ≤ 1 - δ := by linarith only [he]
  rw [div_le_iff₀ hn,Nat.cast_succ] at he'
  linarith only [he',hfloor]

theorem packing :
    Nat.card J ≤ 2^⌊(N:ℝ)*(1-δ)⌋₊ := by
  have b := Nat.card_le_card_of_injective _ (residues P a hN h h' sep)
  rwa [Nat.card_zmod] at b

#print axioms residues
#print axioms packing

end Graviterra.Probe.FiniteStage

end
end ProbePacking

section ProbeGraphs

/-!
# Graviterra — exact finite graph distance

The intersection of two graph probes is a copy of the kernel of
the difference of the two slopes, in each frame. For isomorphic
slopes one may divide on the right by the second slope before
counting. All normalizations are relative to the full frame space.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage

open Shear Hat Function

variable (I : Type) {V : Type} [AddCommGroup V]

def graph (A : AddMonoid.End V) : AddSubgroup (I → V × V) where
  carrier := {x | ∀ i, (x i).2 = A (x i).1}
  zero_mem' := fun _ => (map_zero A).symm
  add_mem' := by
    intro x y hx hy i
    change (x i).2 + (y i).2 = A ((x i).1 + (y i).1)
    rw [hx i,hy i,map_add]
  neg_mem' := by
    intro x hx i
    change -(x i).2 = A (-(x i).1)
    rw [hx i,map_neg]

variable (A B : AddMonoid.End V)

lemma inter_card :
    Nat.card ↥(graph I A ⊓ graph I B) = Nat.card (I → (A-B).ker) := by
  apply Nat.card_congr
  exact {
    toFun := fun x i => ⟨(x.val i).1,sub_eq_zero.mpr
      (((show ∀ j, (x.val j).2 = A (x.val j).1 from x.property.1) i).symm.trans
        ((show ∀ j, (x.val j).2 = B (x.val j).1 from x.property.2) i))⟩
    invFun := fun y => ⟨fun i => ((y i).val,A (y i).val),
      fun _ => rfl,fun i => sub_eq_zero.mp (y i).property⟩
    left_inv := fun x => Subtype.ext (funext fun i => Prod.ext rfl
      ((show ∀ j, (x.val j).2 = A (x.val j).1 from x.property.1) i).symm)
    right_inv := fun _ => rfl }

lemma graph_card : Nat.card (graph I A) = Nat.card (I → V) := by
  apply Nat.card_congr
  exact {
    toFun := fun x i => (x.val i).1
    invFun := fun y => ⟨fun i => (y i,A (y i)),fun _ => rfl⟩
    left_inv := fun x => Subtype.ext (funext fun i => Prod.ext rfl
      ((show ∀ j, (x.val j).2 = A (x.val j).1 from x.property) i).symm)
    right_inv := fun _ => rfl }

lemma kernel_transform {H : AddMonoid.End V} (h : A = H * B) (hb : Bijective B) :
    Nat.card (A-B).ker = Nat.card (H-1).ker := by
  have e (x : V) : (A-B) x = (H-1) (B x) := by rw [h]; rfl
  let g : (A-B).ker → (H-1).ker := fun x =>
    ⟨B x.val,(e x.val).symm.trans x.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨fun _ _ q => Subtype.ext (hb.1 (congrArg Subtype.val q)),?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := hb.2 y
  exact ⟨⟨x,(e x).trans hy⟩,rfl⟩

lemma pair_count [Finite I] {H : AddMonoid.End V} (h : A = H * B) (hb : Bijective B) :
    Nat.card (↥(graph I A ⊓ graph I B) × ↥(graph I A ⊓ graph I B)) =
      Nat.card (I → (diag H H - 1).ker) := by
  have e : diag H H - 1 = diag (H-1) (H-1) :=
    AddMonoidHom.ext fun _ => Prod.ext rfl rfl
  have hd : Nat.card (diag H H - 1).ker = Nat.card (H-1).ker * Nat.card (H-1).ker := by
    rw [e]
    exact null_diag (H-1) (H-1)
  rw [Nat.card_prod,inter_card,Nat.card_fun,Nat.card_fun,hd,kernel_transform A B h hb,mul_pow]

variable [Finite I] [Nonempty I]

lemma copies (E R : Type) : size (I → E) (I → R) = size E R := by
  unfold size
  rw [Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
    mul_div_mul_left _ _ (by exact_mod_cast (Nat.card_pos (α := I)).ne')]

variable [Finite V]

theorem graph_half [Nontrivial V] : 2 * size (I → V × V) (graph I A) = 1 := by
  rw [two_mul,← size_prod,← size_self (I → V × V)]
  unfold size
  rw [Nat.card_prod,graph_card,Nat.card_fun,Nat.card_fun,Nat.card_prod,mul_pow]

theorem graph_gap [Nontrivial V] {H : AddMonoid.End V}
    (h : A = H * B) (hb : Bijective B) :
    gap (graph I A) (graph I B) = 1 - defect (diag H H - 1) := by
  have hs : size (I → V × V) (graph I A) + size (I → V × V) (graph I B) = 1 := by
    linarith only [graph_half I A,graph_half I B]
  rw [gap,hs]
  apply congrArg (fun t : ℝ => 1 - t)
  rw [two_mul,← size_prod]
  refine Eq.trans ?_ (copies I (V × V) (diag H H - 1).ker)
  unfold size
  rw [pair_count I A B h hb]

#print axioms inter_card
#print axioms graph_card
#print axioms kernel_transform
#print axioms graph_half
#print axioms graph_gap

end Graviterra.Probe.FiniteStage

end
end ProbeGraphs

section ProbeFiniteSensor

/-!
# Graviterra — exact reduction of the graph distance to one shear kernel

The fixed finite probe is the same exterior-slot graph used on the
limiting function space. For integer exponents a and b the distance
is one minus the defect of the shift with parameter 4(b-a).
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage
open Shear Function

section
variable {V : Type} [AddCommGroup V] {A B H : AddMonoid.End V}

lemma diag_injective (e : diag A A = diag B B) : A = B :=
  AddMonoidHom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun e (x,0))

lemma diag_bijective (e : Bijective (diag A A)) : Bijective A := by
  constructor
  · intro x y h
    have q : diag A A (x,0) = diag A A (y,0) := Prod.ext h rfl
    exact congrArg Prod.fst (e.1 q)
  intro y
  obtain ⟨x,hx⟩ := e.2 (y,0)
  exact ⟨x.1,congrArg Prod.fst hx⟩

theorem graph_action (I : Type) (h : H * A = B * H) (e : Bijective H) :
    (graph I A).map (repeatFrame I (diag H H)) = graph I B := by
  have u (x : V) : H (A x) = B (H x) := DFunLike.congr_fun h x
  have d : Bijective (diag H H) := by
    refine ⟨diag_inj e.1 e.1,fun x => ?_⟩
    obtain ⟨y,hy⟩ := e.2 x.1
    obtain ⟨z,hz⟩ := e.2 x.2
    exact ⟨(y,z),Prod.ext hy hz⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    change H (x i).2 = B (H (x i).1)
    rw [hx i,u]
  intro hy
  obtain ⟨x,rfl⟩ := (repeatFrame_bij I (diag H H) d).2 y
  refine ⟨x,fun i => e.1 ?_,rfl⟩
  rw [u]
  exact hy i

end

variable (N m : ℕ)

def motion (c : ℤ) := affineHalf (T N 1 c m) 1 c

def slopeAt (a : ℤ) := affineHalf (T N 3 (-4*a) m) 3 (-4*a)

def trial (I : Type) : AddSubgroup (I → Stage N (m+1)) := graph I (slopeAt N m 0)

theorem motion_bij (c : ℤ) : Bijective (motion N m c) := by
  apply diag_bijective
  change Bijective (T N 1 c (m+1))
  have h (b : ℤ) : LeftInverse (T N 1 (-b) (m+1)) (T N 1 b (m+1)) := by
    intro x
    change (T N 1 (-b) (m+1) * T N 1 b (m+1)) x = x
    rw [T_mul,one_mul,one_mul,neg_add_cancel,T_one]
    rfl
  refine ⟨(h c).injective,?_⟩
  have e := (h (-c)).surjective
  rwa [neg_neg] at e

theorem ratio (a b : ℤ) :
    slopeAt N m a = motion N m (4*(b-a)) * slopeAt N m b := by
  apply diag_injective
  rw [← diag_mul]
  change T N 3 (-4*a) (m+1) = T N 1 (4*(b-a)) (m+1) * T N 3 (-4*b) (m+1)
  rw [T_mul,one_mul,one_mul]
  congr 1
  ring

theorem slope_bij (a : ℤ) : Bijective (slopeAt N m a) := by
  rw [ratio N m a 0]
  have h : Bijective (slopeAt N m 0) := by
    apply diag_bijective
    unfold slopeAt
    rw [mul_zero]
    exact L_bij N (m+1)
  exact (motion_bij N m _).comp h

theorem move (a : ℤ) :
    motion N m (a*2) * slopeAt N m 0 = slopeAt N m a * motion N m (a*2) := by
  apply diag_injective
  rw [← diag_mul,← diag_mul]
  change T N 1 (a*2) (m+1) * T N 3 (-4*0) (m+1) =
    T N 3 (-4*a) (m+1) * T N 1 (a*2) (m+1)
  rw [T_mul,T_mul,one_mul,mul_one]
  congr 1
  ring

variable (I : Type)

theorem trial_graph (a : ℤ) :
    (trial N m I).map (translate I N (m+1) a) = graph I (slopeAt N m a) :=
  graph_action I (move N m a) (motion_bij N m _)

theorem trial_window :
    (trial N m I : Set (I → Stage N (m+1))) =
      window (repeatFrame I (left N (m+1))) (repeatFrame I (L N (m+1)) *
        repeatFrame I (swap N (m+1)) * repeatFrame I (left N (m+1))) := by
  let D := affineHalf (T N 3 0 m) 3 0
  have h : slopeAt N m 0 = D := by unfold slopeAt; rw [mul_zero]
  ext x
  change (∀ i, (x i).2 = slopeAt N m 0 (x i).1) ↔
    x - repeatFrame I (left N (m+1)) x =
      (repeatFrame I (L N (m+1)) * repeatFrame I (swap N (m+1)) *
        repeatFrame I (left N (m+1))) x
  rw [h]
  constructor
  · intro hx
    funext i
    change ((x i).1 - (x i).1,(x i).2 - 0) = (D 0,D (x i).1)
    rw [sub_self,sub_zero,map_zero,hx i]
  intro hx i
  have e : (x i).2 - 0 = D (x i).1 := congrArg Prod.snd (congrFun hx i)
  rwa [sub_zero] at e

variable [Finite I] [Nonempty I]

theorem exact_gap (hN : 0 < N) (a b : ℤ) :
    gap ((trial N m I).map (translate I N (m+1) a))
        ((trial N m I).map (translate I N (m+1) b)) =
      1 - defect (T N 1 (4*(b-a)) (m+1) - 1) := by
  let : Nontrivial (Stage N m) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [card_stage]
    exact one_lt_pow₀ (by decide) (by positivity)
  rw [trial_graph,trial_graph]
  exact graph_gap I _ _ (ratio N m a b) (slope_bij N m b)

#print axioms graph_action
#print axioms move
#print axioms ratio
#print axioms trial_graph
#print axioms trial_window
#print axioms exact_gap

end Graviterra.Probe.FiniteStage

end
end ProbeFiniteSensor
