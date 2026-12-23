module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TetraStereo.Gaussian.Part02

@[expose] public section

section ScalarDigits

/-!
# Graviterra — explicit binary injection into the ordinary scalar field

The co-countable conclusion has genuine instances. This proof constructs
a different compatible integer for each binary sequence.
-/

noncomputable section
namespace Graviterra.Dyadic
open Function Set Cardinal
open scoped Cardinal

def code (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => code s n + if s n then 2^n else 0

lemma code_mod (s : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (code s n : Res m) = ↑(code s m) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hz : ((2^n : ℕ) : Res m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ h)
    rw [code,Nat.cast_add,ih]
    split <;> simp only [hz,Nat.cast_zero,add_zero]

def integer (s : ℕ → Bool) : Int2 :=
  ⟨fun n => (code s n : Res n),fun _ _ le => (map_natCast _ _).trans (code_mod s le)⟩

lemma code_lt (s : ℕ → Bool) (n : ℕ) : code s n < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,pow_succ,mul_two]
    split
    · exact Nat.add_lt_add_right ih _
    exact Nat.add_lt_add_of_lt_of_le ih (Nat.zero_le _)

theorem integer_inj : Injective integer := by
  intro s t h
  have he (n) : code s n = code t n := by
    have hm : (code s n : Res n) = ↑(code t n) := congrArg (ev n) h
    have hl := congrArg ZMod.val hm
    rwa [ZMod.val_natCast_of_lt (code_lt s n),ZMod.val_natCast_of_lt (code_lt t n)] at hl
  funext n
  have hn := he (n+1)
  rw [code,code,he n] at hn
  have heq := Nat.add_left_cancel hn
  cases hs : s n <;> cases ht : t n <;> simp [hs,ht] at heq ⊢
  exact (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)) heq.symm

def number (s : ℕ → Bool) : Field2 := algebraMap Int2 Field2 (integer s)

theorem number_inj : Injective number :=
  (IsFractionRing.injective Int2 Field2).comp integer_inj

theorem outside {bad : Set Field2} (h : bad.Countable) : ∃ z : Field2, z ∉ bad := by
  by_contra! hall
  have hc : (Set.univ : Set (ℕ → Bool)).Countable :=
    (h.preimage number_inj).mono (fun s _ => hall (number s))
  let _ := Set.countable_univ_iff.mp hc
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hf fun i => !f i i
  have ne : f n n = !f n n := congrFun hn n
  cases eq : f n n <;> simp [eq] at ne

#print axioms number_inj
#print axioms outside

end Graviterra.Dyadic
end

end ScalarDigits

section ScalarFractions

/-!
# Graviterra — scalar fractions acting in a noncommutative ring

A representation of an integral domain in any ring that carries its
nonzero elements to units extends to its field of fractions. Fractions
commute with every operator commuting with the original coefficients.
-/

noncomputable section
namespace Graviterra.ScalarFractions

variable {D A : Type} [CommRing D] [IsDomain D] [Ring A]
variable (f : D →+* A) (unit : ∀ a, a ≠ 0 → IsUnit (f a))

local notation "K" => FractionRing D
local notation "i" => algebraMap D (FractionRing D)

lemma ratio (z : K) : ∃ a b : D, b ≠ 0 ∧ z * i b = i a := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors D) z
  exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp b.property,he⟩

def Represents (z : K) (x : A) : Prop :=
  ∀ a b, b ≠ 0 → z * i b = i a → x * f b = f a

include unit

omit [IsDomain D] in
lemma by_one {z : K} {x : A} (a b : D) (hb : b ≠ 0)
    (hz : z * i b = i a) (hx : x * f b = f a) : Represents f z x := by
  intro c d _ hd
  have he : a * d = c * b := by
    apply IsFractionRing.injective D K
    rw [map_mul,map_mul,← hz,← hd]
    ring
  apply (unit b hb).mul_right_cancel
  rw [mul_assoc,← map_mul,mul_comm, map_mul,← mul_assoc,hx,← map_mul,he,map_mul]

lemma existence (z : K) : ∃ x, Represents f z x := by
  obtain ⟨a,b,hb,hz⟩ := ratio z
  obtain ⟨u,hu⟩ := unit b hb
  refine ⟨f a * ↑u⁻¹,by_one f unit a b hb hz ?_⟩
  rw [← hu,mul_assoc,Units.inv_mul,mul_one]

variable {f}

theorem unique {z : K} {x y : A} (hx : Represents f z x) (hy : Represents f z y) : x = y := by
  obtain ⟨a,b,hb,hz⟩ := ratio z
  exact (unit b hb).mul_right_cancel ((hx _ _ hb hz).trans (hy _ _ hb hz).symm)

theorem commutes {z : K} {x y : A} (hx : Represents f z x) (hy : ∀ a, f a * y = y * f a) :
    x * y = y * x := by
  obtain ⟨a,b,hb,hz⟩ := ratio z
  apply (unit b hb).mul_right_cancel
  rw [mul_assoc,← hy,← mul_assoc,hx _ _ hb hz,hy,mul_assoc,hx _ _ hb hz]

variable (f)

def value (z : K) : A := (existence f unit z).choose

lemma rep (z : K) : Represents f z (value f unit z) := (existence f unit z).choose_spec

lemma val_mul (x y : K) : value f unit (x * y) = value f unit x * value f unit y := by
  obtain ⟨a,b,hb,hx⟩ := ratio x
  obtain ⟨c,d,hd,hy⟩ := ratio y
  have eq : x * y * i (b*d) = i (a*c) := by
    rw [map_mul,map_mul,← hx,← hy]
    ring
  have comm : value f unit y * f b = f b * value f unit y :=
    commutes unit (rep f unit y) (fun e => by rw [← map_mul,mul_comm,map_mul])
  apply unique unit (rep f unit _)
  apply by_one f unit (a*c) (b*d) (mul_ne_zero hb hd) eq
  rw [map_mul,← mul_assoc,mul_assoc _ (value f unit y) (f b),comm,← mul_assoc,
    rep f unit x _ _ hb hx,mul_assoc,rep f unit y _ _ hd hy,map_mul]

lemma val_add (x y : K) : value f unit (x + y) = value f unit x + value f unit y := by
  obtain ⟨a,b,hb,hx⟩ := ratio x
  obtain ⟨c,d,hd,hy⟩ := ratio y
  have eq : (x+y) * i (b*d) = i (a*d+c*b) := by
    rw [map_add,map_mul,map_mul,map_mul,← hx,← hy]
    ring
  apply unique unit (rep f unit _)
  apply by_one f unit (a*d+c*b) (b*d) (mul_ne_zero hb hd) eq
  rw [add_mul,map_add]
  congr 1
  · rw [map_mul,← mul_assoc,rep f unit x _ _ hb hx,map_mul]
  rw [mul_comm b d,map_mul,← mul_assoc,rep f unit y _ _ hd hy,map_mul]

lemma val_base (a : D) : value f unit (i a) = f a := by
  have he := rep f unit (i a) a 1 one_ne_zero (by simp)
  simpa using he

def extend : K →+* A where
  toFun := value f unit
  map_zero' := by simpa using val_base f unit 0
  map_one' := by simpa using val_base f unit 1
  map_mul' := val_mul f unit
  map_add' := val_add f unit

theorem extends_base (a : D) : extend f unit (i a) = f a := val_base f unit a

theorem central (z : K) (y : A) (hy : ∀ a, f a * y = y * f a) :
    extend f unit z * y = y * extend f unit z := commutes unit (rep f unit z) hy

#print axioms extend
#print axioms central
#print axioms extends_base

end Graviterra.ScalarFractions
end

end ScalarFractions

section HatLength

/-!
# Graviterra — finite image entropy and the arithmetic function quotient

At depth n the input alphabet is a finite abelian group. We charge a function
the logarithm of the size of its attained image, divided by the logarithm
of the alphabet size. Quotient only by functions with negligible image.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

/-- General finite alphabets, with the number of readout positions going to infinity. -/
structure System where
  V : ℕ → Type
  [group : ∀ n, AddCommGroup (V n)]
  [fin : ∀ n, Fintype (V n)]
  [nt : ∀ n, Nontrivial (V n)]
  U : Ultrafilter ℕ
  cofinal : (U : Filter ℕ) ≤ atTop

attribute [instance] System.group System.fin System.nt

variable {E A B C I : Type}

/-- Length in units of a single copy of the base alphabet. -/
def size (E A : Type) : ℝ := Real.log (Nat.card A) / Real.log (Nat.card E)

lemma size_congr (E : Type) (e : A ≃ B) : size E A = size E B := by
  unfold size
  rw [Nat.card_congr e]

variable [Finite E] [Nontrivial E]

lemma log_pos (E : Type) [Finite E] [Nontrivial E] : 0 < Real.log (Nat.card E) := by
  apply Real.log_pos
  exact_mod_cast Finite.one_lt_card (α := E)

lemma size_nonneg (E A : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A] :
    0 ≤ size E A := by
  apply div_nonneg _ (log_pos E).le
  apply Real.log_nonneg
  exact_mod_cast Nat.card_pos (α := A)

lemma size_le (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    (h : Nat.card A ≤ Nat.card B) : size E A ≤ size E B := by
  apply div_le_div_of_nonneg_right _ (log_pos E).le
  apply Real.log_le_log
  · exact_mod_cast Nat.card_pos (α := A)
  exact_mod_cast h

lemma size_prod (E A B : Type) [Finite A] [Finite B] [Nonempty A] [Nonempty B] :
    size E (A × B) = size E A + size E B := by
  unfold size
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, add_div]
  · exact_mod_cast (Nat.card_pos (α := A)).ne'
  · exact_mod_cast (Nat.card_pos (α := B)).ne'

lemma size_pi (E : Type) [Fintype I] (B : I → Type) [∀ i, Finite (B i)]
    [∀ i, Nonempty (B i)] : size E (∀ i, B i) = ∑ i, size E (B i) := by
  unfold size
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod]
  · simp only [div_eq_mul_inv, Finset.sum_mul]
  intro i _
  exact_mod_cast (Nat.card_pos (α := B i)).ne'

lemma size_self (E : Type) [Finite E] [Nontrivial E] : size E E = 1 :=
  div_self (log_pos E).ne'

lemma size_power (E I : Type) [Finite E] [Nontrivial E] [Fintype I] :
    size E (I → E) = Fintype.card I := by
  rw [size_pi E (fun _ : I => E)]
  simp [size_self]

lemma size_sub (E : Type) [Finite E] [Nontrivial E] [Finite A] [AddCommGroup A]
    (P : AddSubgroup A) : size E P ≤ size E A :=
  size_le E (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ P))))

lemma size_map (E : Type) [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →+ B) : size E A = size E f.range + size E f.ker := by
  rw [← size_congr E (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
    ← size_prod]
  unfold size
  rw [Nat.card_prod, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker]

/-- An observable cannot distinguish more inputs than one determining it. -/
lemma size_observe (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    [Finite C] (f : A → B) (g : A → C)
    (h : ∀ x y, g x = g y → f x = f y) :
    size E (range f) ≤ size E (range g) := by
  let φ : range f → range g := fun b => ⟨g b.property.choose, mem_range_self _⟩
  have hin : Injective φ := by
    intro x y he
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val he)).trans
      y.property.choose_spec)
  exact size_le E (Nat.card_le_card_of_injective _ hin)

lemma size_pair (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    {D : Type} (f : A → B) (g : A → C) (t : A → D)
    (h : ∀ x y, g x = g y → t x = t y → f x = f y) :
    size E (range f) ≤ size E (range g) + size E (range t) := by
  let φ : range f → range g × range t :=
    fun b => (⟨g b.property.choose, mem_range_self _⟩,
              ⟨t b.property.choose, mem_range_self _⟩)
  have hin : Injective φ := by
    intro x y he
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans ((h _ _
      (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he)).trans
      y.property.choose_spec)
  rw [← size_prod]
  exact size_le E (Nat.card_le_card_of_injective _ hin)

variable (S : System)

/-- Stage index n corresponds to positive depth N = n + 1. -/
abbrev Ω (n : ℕ) := Fin (n + 1) → S.V n
abbrev Raw := (n : ℕ) → Ω S n → S.V n
abbrev along : Filter ℕ := S.U

lemma bounded_limit {f : ℕ → ℝ} {b : ℝ} (hf : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ b) :
    Tendsto f (along S) (𝓝 (limUnder (along S) f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).ultrafilter_le_nhds'
    (S.U.map f) (show ∀ᶠ n in along S, f n ∈ Icc 0 b from
      Eventually.of_forall (fun n => ⟨hf n,hb n⟩))
  exact tendsto_nhds_limUnder ⟨x,hx⟩

def cost {A : ℕ → Type} (f : (n : ℕ) → Ω S n → A n) (n : ℕ) :=
  size (S.V n) (range (f n))

def Tiny {A : ℕ → Type} (f : (n : ℕ) → Ω S n → A n) : Prop :=
  Tendsto (cost S f) (along S) (𝓝 0)

variable {S} {X Y Z : ℕ → Type}
variable {f : (n : ℕ) → Ω S n → X n} {g : (n : ℕ) → Ω S n → Y n}
variable {t : (n : ℕ) → Ω S n → Z n}

lemma Tiny.observe [∀ n, Finite (X n)] (hf : Tiny S f)
    (h : ∀ n x y, f n x = f n y → g n x = g n y) : Tiny S g :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => size_nonneg _ _) (fun n => size_observe _ _ _ (h n))

lemma Tiny.pair (hf : Tiny S f) (hg : Tiny S g)
    (h : ∀ n x y, f n x = f n y → g n x = g n y → t n x = t n y) : Tiny S t := by
  have upper := Tendsto.add hf hg
  rw [zero_add] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => size_nonneg _ _) (fun n => size_pair _ _ _ _ (h n))

lemma tiny_const (S : System) (x : (n : ℕ) → X n) :
    Tiny S (fun n _ => x n) := by
  have h : cost S (fun n _ => x n) = fun _ => 0 := by
    funext n
    simp [cost, size, Set.range_const]
  rw [Tiny,h]
  exact tendsto_const_nhds

def noise (S : System) : AddSubgroup (Raw S) where
  carrier := {f | Tiny S f}
  zero_mem' := tiny_const S (fun _ => 0)
  add_mem' := by
    intro f g hf hg
    exact Tiny.pair hf hg (fun n x y h k => congrArg₂ (· + ·) h k)
  neg_mem' := by
    intro f hf
    exact Tiny.observe hf fun n x y h => congrArg Neg.neg h

abbrev Space (S : System) := Raw S ⧸ noise S
abbrev realize (S : System) := QuotientAddGroup.mk' (noise S)

lemma realizes_zero (S : System) (f : Raw S) : realize S f = 0 ↔ Tiny S f :=
  QuotientAddGroup.eq_zero_iff _

lemma realizes_eq (S : System) (f g : Raw S) :
    realize S f = realize S g ↔ Tiny S (f-g) := by
  rw [← realizes_zero, map_sub, sub_eq_zero]

lemma onto (S : System) : Surjective (realize S) :=
  QuotientAddGroup.mk'_surjective _

#print axioms size_pair
#print axioms size_map
#print axioms bounded_limit
#print axioms realizes_eq
#print axioms onto

end Graviterra.Hat

end
end HatLength

section HatEnd

/-!
# Graviterra — lifting finite endomorphisms to the function quotient

A sequence of endomorphisms acts on the function model. A kernel of
negligible logarithmic size gives an honest automorphism of the quotient.
Polynomial evaluation over the integers commutes with the construction.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Function Polynomial Set
open scoped Topology

variable (S : System)

/-- The canonical integer algebra, fixing the additive-group projection
used for the quotient in the endomorphism ring. -/
instance endIntAlgebra : Algebra ℤ (AddMonoid.End (Space S)) :=
  Ring.toIntAlgebra (AddMonoid.End (Space S))

abbrev Operators := (n : ℕ) → AddMonoid.End (S.V n)

def operate (T : Operators S) : AddMonoid.End (Raw S) where
  toFun f n w := T n (f n w)
  map_zero' := by ext n w; exact map_zero _
  map_add' f g := by ext n w; exact map_add _ _ _

def descend (T : Operators S) : AddMonoid.End (Space S) :=
  QuotientAddGroup.lift (noise S) ((realize S).comp (operate S T)) (by
    intro f hf
    exact (realizes_zero S _).mpr (Tiny.observe hf (fun n x y he => congrArg (T n) he)))

lemma descend_apply (T : Operators S) (f : Raw S) :
    descend S T (realize S f) = realize S (operate S T f) := rfl

def liftEnd : Operators S →+* AddMonoid.End (Space S) where
  toFun := descend S
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_zero (realize S)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    rfl
  map_add' T U := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_add (realize S) (operate S T f) (operate S U f)
  map_mul' T U := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    rfl

theorem liftEnd_apply (T : Operators S) (f : Raw S) :
    liftEnd S T (realize S f) = realize S (fun n w => T n (f n w)) := rfl

lemma tiny_range {A : ℕ → Type} [∀ n, Finite (A n)] (f : ∀ n, Ω S n → A n)
    (h : Tendsto (fun n => size (S.V n) (A n)) (along S) (𝓝 0)) : Tiny S f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => size_nonneg _ _) (fun _ => size_le _ (Nat.card_le_card_of_injective _
      (Subtype.val_injective (p := (· ∈ range _)))))

lemma cokernel_size {A : Type} [AddCommGroup A] [Finite A] (T : AddMonoid.End A) :
    size A (A ⧸ T.range) = size A T.ker := by
  have h : size A A = size A (A ⧸ T.range) + size A T.range := by
    rw [← size_prod]
    unfold size
    rw [Nat.card_prod, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T.range]
  exact add_left_cancel ((add_comm ..).trans (h.symm.trans (size_map _ T)))

lemma liftEnd_injective (T : Operators S)
    (h : Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0)) :
    Injective (liftEnd S T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := onto S x
  rw [liftEnd_apply,realizes_zero] at hx
  let pick (n : ℕ) (y : (T n).range) := y.property.choose
  let val (n : ℕ) (w : Ω S n) : (T n).range := ⟨T n (f n w),⟨f n w,rfl⟩⟩
  let g : Raw S := fun n w => pick n (val n w)
  have hg : Tiny S g := hx.observe fun n _ _ he => congrArg (pick n) (Subtype.ext he)
  have hk (n : ℕ) (w : Ω S n) : f n w - g n w ∈ (T n).ker := by
    erw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact (val n w).property.choose_spec.symm
  have he : Tiny S (f-g) := (tiny_range S (fun n w => (⟨_,hk n w⟩ : (T n).ker)) h).observe
    (fun _ _ _ h' => congrArg Subtype.val h')
  exact ((realizes_eq S _ _).mpr he).trans ((realizes_zero S _).mpr hg)

lemma liftEnd_surjective (T : Operators S)
    (h : Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0)) :
    Surjective (liftEnd S T) := by
  intro x
  obtain ⟨f,rfl⟩ := onto S x
  let q := fun n => QuotientAddGroup.mk' (T n).range
  let pick := fun n => surjInv (QuotientAddGroup.mk'_surjective (T n).range)
  let g : Raw S := fun n w => pick n (q n (f n w))
  have hc : Tiny S (fun n w => q n (f n w)) := by
    apply tiny_range
    simpa only [cokernel_size] using h
  have hg : Tiny S g := hc.observe fun n _ _ he => congrArg (pick n) he
  have hr (n : ℕ) (w : Ω S n) : f n w - g n w ∈ (T n).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp
      (rightInverse_surjInv (QuotientAddGroup.mk'_surjective (T n).range) (q n (f n w))).symm
  let a : Raw S := fun n w => (hr n w).choose
  refine ⟨realize S a, ?_⟩
  rw [liftEnd_apply, show (fun n w => T n (a n w)) = f-g from
    funext fun n => funext fun w => (hr n w).choose_spec, map_sub,
    (realizes_zero S _).mpr hg, sub_zero]

theorem liftEnd_bijective (T : Operators S)
    (h : Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0)) :
    Bijective (liftEnd S T) :=
  ⟨liftEnd_injective S T h,liftEnd_surjective S T h⟩

theorem liftEnd_aeval (T : Operators S) (p : ℤ[X]) :
    aeval (liftEnd S T) p = liftEnd S (fun n => aeval (T n) p) := by
  refine (aeval_algHom_apply (RingHom.toIntAlgHom (S := AddMonoid.End (Space S))
    (liftEnd S)) T p).trans ?_
  exact congrArg (liftEnd S) (funext fun n => aeval_pi_apply₂ T p n)

def Regular (T : Operators S) : Prop :=
  ∀ p : ℤ[X], p ≠ 0 →
    Tendsto (fun n => size (S.V n) (aeval (T n) p).ker) (along S) (𝓝 0)

theorem regular_bijective (T : Operators S) (h : Regular S T) (p : ℤ[X]) (hp : p ≠ 0) :
    Bijective (aeval (liftEnd S T) p) := by
  rw [liftEnd_aeval]
  exact liftEnd_bijective S _ (h p hp)

#print axioms liftEnd_bijective
#print axioms liftEnd_aeval
#print axioms regular_bijective

end Graviterra.Hat

end
end HatEnd

section HatField

/-!
# Graviterra — rational and rational-function actions on arithmetic quotients

The identity of a module is a localization map whenever every denominator
acts bijectively. This extends a ring of operators into a possibly
noncommutative endomorphism ring without assuming the latter is a field.
In particular the rational-function field, represented by Frac(ℤ[X]),
acts with X equal to the given lifted operator.
-/

noncomputable section
namespace Graviterra.Hat

open Function Filter Polynomial
open scoped Topology nonZeroDivisors

variable {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V]

theorem extend_scalars (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    (g : R →+* AddMonoid.End V) (h : ∀ a : R, a ≠ 0 → Bijective (g a)) :
    ∃ f : F →+* AddMonoid.End V, ∀ a : R, f (algebraMap R F a) = g a := by
  let : Module R V := Module.compHom V g
  let i := (LinearMap.id : V →ₗ[R] V)
  let : IsLocalizedModule R⁰ i := {
    map_units := fun a => (Module.End.isUnit_iff _).mpr
      (h a.val (mem_nonZeroDivisors_iff_ne_zero.mp a.property))
    surj := fun v => ⟨(v,1),one_smul _ _⟩
    exists_of_eq := fun {x y} he => ⟨1,congrArg (fun v => (1 : R⁰) • v) (show x = y from he)⟩ }
  let : Module F V := IsLocalizedModule.module R⁰ i
  let : IsScalarTower R F V := IsLocalizedModule.isScalarTower_module R⁰ i
  exact ⟨Module.toAddMonoidEnd F V,fun a =>
    AddMonoidHom.ext fun v => IsScalarTower.algebraMap_smul F a v⟩

variable (S : System)

def CharZeroDefect : Prop :=
  ∀ a : ℤ, a ≠ 0 → Tendsto (fun n => size (S.V n)
    (a : AddMonoid.End (S.V n)).ker) (along S) (𝓝 0)

lemma regular_int (T : Operators S) (h : Regular S T) : CharZeroDefect S := by
  intro a ha
  have ht := h (C a) (C_ne_zero.mpr ha)
  simpa only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom] using ht

lemma int_bijective (h : CharZeroDefect S) (a : ℤ) (ha : a ≠ 0) :
    Bijective (a : AddMonoid.End (Space S)) := by
  have ht := liftEnd_bijective S (fun n => (a : AddMonoid.End (S.V n))) (h a ha)
  have he : liftEnd S (fun n => (a : AddMonoid.End (S.V n))) =
      (a : AddMonoid.End (Space S)) := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_zsmul (realize S) a f
  rwa [he] at ht

@[implicit_reducible] def rational (h : CharZeroDefect S) : Module ℚ (Space S) :=
  Module.compHom (Space S) (extend_scalars ℚ (Int.castRingHom (AddMonoid.End (Space S)))
    (int_bijective S h)).choose

theorem rational_functions (T : Operators S) (h : Regular S T) :
    ∃ f : RatFunc ℤ →+* AddMonoid.End (Space S),
      ∀ p : ℤ[X], f (algebraMap ℤ[X] (RatFunc ℤ) p) = aeval (liftEnd S T) p :=
  extend_scalars (R := ℤ[X]) (V := Space S) (RatFunc ℤ)
    (aeval (R := ℤ) (liftEnd S T)).toRingHom (regular_bijective S T h)

def fieldAction (T : Operators S) (h : Regular S T) :
    RatFunc ℤ →+* AddMonoid.End (Space S) := (rational_functions S T h).choose

lemma fieldAction_poly (T : Operators S) (h : Regular S T) (p : ℤ[X]) :
    fieldAction S T h (algebraMap ℤ[X] (RatFunc ℤ) p) = aeval (liftEnd S T) p :=
  (rational_functions S T h).choose_spec p

lemma fieldAction_X (T : Operators S) (h : Regular S T) :
    fieldAction S T h RatFunc.X = liftEnd S T := by
  rw [← RatFunc.algebraMap_X,fieldAction_poly,aeval_X]

@[implicit_reducible] def functionModule (T : Operators S) (h : Regular S T) : Module (RatFunc ℤ) (Space S) :=
  Module.compHom (Space S) (fieldAction S T h)

theorem scalar_X (T : Operators S) (h : Regular S T) (x : Space S) :
    letI := functionModule S T h
    (RatFunc.X : RatFunc ℤ) • x = liftEnd S T x :=
  DFunLike.congr_fun (fieldAction_X S T h) x

#print axioms extend_scalars
#print axioms regular_int
#print axioms int_bijective
#print axioms rational
#print axioms rational_functions
#print axioms fieldAction_X
#print axioms scalar_X

end Graviterra.Hat

end
end HatField

section ScalarResidue

/-!
# Graviterra — ordinary scalar multiplication on a finite-alphabet quotient

For each alphabet we require annihilation by a power of two and require
that every fixed nonzero integer have vanishing normalized kernel length.
We construct ordinary multiplication by the entire dyadic field.
-/

noncomputable section
namespace Graviterra.Dyadic

open Function Hat

variable {n : ℕ} {A : Type} [Ring A]

lemma cast_mod (h : ((2^n : ℕ) : A) = 0) (a : ℕ) :
    ((a % 2^n : ℕ) : A) = (a : A) := by
  have e := congrArg (fun b : ℕ => (b : A)) (Nat.mod_add_div a (2^n))
  simpa only [Nat.cast_add,Nat.cast_mul,h,zero_mul,add_zero] using e

def residueMap (h : ((2^n : ℕ) : A) = 0) : Res n →+* A where
  toFun a := a.val
  map_one' := by
    have e : ((1 : Res n).val : A) = ↑((1 : ℕ) % (2^n)) := by
      simpa using congrArg (fun k : ℕ => (k : A)) (ZMod.val_natCast (2^n) 1)
    rw [e,cast_mod h,Nat.cast_one]
  map_zero' := by rw [ZMod.val_zero,Nat.cast_zero]
  map_add' _ _ := by rw [ZMod.val_add,cast_mod h,Nat.cast_add]
  map_mul' _ _ := by rw [ZMod.val_mul,cast_mod h,Nat.cast_mul]

lemma unit_end {V : Type} [AddCommGroup V] (L : AddMonoid.End V) (h : Bijective L) :
    IsUnit L := by
  let e := AddEquiv.ofBijective L h
  refine ⟨⟨L,e.symm.toAddMonoidHom,?_,?_⟩,rfl⟩
  · exact AddMonoidHom.ext fun x => e.apply_symm_apply x
  exact AddMonoidHom.ext fun x => e.symm_apply_apply x

lemma bij_end {V : Type} [AddCommGroup V] {L : AddMonoid.End V} (h : IsUnit L) :
    Bijective L := by
  obtain ⟨e,rfl⟩ := h
  have h₁ : LeftInverse (e⁻¹.val : V → V) (e.val : V → V) :=
    fun x => DFunLike.congr_fun e.inv_val x
  have h₂ : RightInverse (e⁻¹.val : V → V) (e.val : V → V) :=
    fun x => DFunLike.congr_fun e.val_inv x
  exact ⟨h₁.injective,h₂.surjective⟩

structure Alphabet (S : Hat.System) where
  depth : ℕ → ℕ
  exponent : ∀ n, ((2^(depth n) : ℕ) : AddMonoid.End (S.V n)) = 0
  good : CharZeroDefect S

variable {S : Hat.System} (B : Alphabet S)

def stage : Int2 →+* Operators S :=
  RingHom.pi fun n => (residueMap (B.exponent n)).comp (ev (B.depth n))

def integral : Int2 →+* AddMonoid.End (Space S) := (liftEnd S).comp (stage B)

theorem integral_unit (x : Int2) (hx : x ≠ 0) : IsUnit (integral B x) := by
  obtain ⟨k,hk⟩ := witness hx
  choose r hr using cofactor hk
  let W : Operators S := fun n => residueMap (B.exponent n) (r (B.depth n))
  have h₁ : stage B x * W = ((2^k : ℕ) : Operators S) := by
    funext n
    change residueMap (B.exponent n) (ev _ x) * residueMap (B.exponent n) (r _) = ↑(2^k : ℕ)
    rw [← map_mul,hr,map_natCast]
  have h₂ : W * stage B x = ((2^k : ℕ) : Operators S) := by
    funext n
    change residueMap (B.exponent n) (r _) * residueMap (B.exponent n) (ev _ x) = ↑(2^k : ℕ)
    rw [← map_mul,mul_comm,hr,map_natCast]
  have hc : Bijective (↑(2^k : ℕ) : AddMonoid.End (Space S)) := by
    have he : (((2^k : ℕ) : ℤ) : AddMonoid.End (Space S)) = ↑(2^k : ℕ) :=
      AddMonoidHom.ext fun x => show ((2^k : ℕ) : ℤ) • x = (2^k : ℕ) • x from
        natCast_zsmul x _
    rw [← he]
    exact int_bijective S B.good _ (Int.natCast_ne_zero.mpr (pow_ne_zero _ (by decide)))
  have ha : Bijective (integral B x * liftEnd S W) := by
    change Bijective (liftEnd S (stage B x) * liftEnd S W)
    rw [← map_mul,h₁,map_natCast]
    exact hc
  have hb : Bijective (liftEnd S W * integral B x) := by
    change Bijective (liftEnd S W * liftEnd S (stage B x))
    rw [← map_mul,h₂,map_natCast]
    exact hc
  apply unit_end
  exact ⟨fun _ _ he => hb.1 (congrArg (liftEnd S W) he),fun y =>
    let ⟨v,hv⟩ := ha.2 y
    ⟨liftEnd S W v,hv⟩⟩

def ordinary : Field2 →+* AddMonoid.End (Space S) :=
  (Hat.extend_scalars Field2 (integral B) (fun x hx => bij_end (integral_unit B x hx))).choose

theorem ordinary_base (x : Int2) :
    ordinary B (algebraMap Int2 Field2 x) = integral B x :=
  (Hat.extend_scalars Field2 (integral B) (fun a ha => bij_end (integral_unit B a ha))).choose_spec x

theorem ordinary_bij (x : Field2) (h : x ≠ 0) : Bijective (ordinary B x) :=
  bij_end (IsUnit.map (ordinary B) h.isUnit)

#print axioms integral_unit
#print axioms ordinary
#print axioms ordinary_base
#print axioms ordinary_bij

end Graviterra.Dyadic
end

end ScalarResidue

section HatLabel

/-!
# Graviterra — arithmetic labels and rank separation

Hats are exact images of function sets in the quotient. Membership is
equivalent to negligible image in the quotient by the stage subgroup.
A surjective readout proves the converse rank test for inclusion.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {S : System} {I J A B : Type}

abbrev Label (S : System) (I : Type) := (n : ℕ) → AddSubgroup (I → S.V n)
abbrev Bundle (S : System) (I : Type) := (n : ℕ) → Ω S n → I → S.V n

def vector (S : System) (I : Type) : Bundle S I →+ (I → Space S) where
  toFun f i := realize S (fun n w => f n w i)
  map_zero' := by ext; exact map_zero (realize S)
  map_add' f g := by ext i; exact map_add (realize S) _ _

lemma vector_onto (S : System) (I : Type) : Surjective (vector S I) := by
  intro x
  choose f hf using fun i => onto S (x i)
  exact ⟨fun n w i => f i n w, funext hf⟩

def hat (P : Label S I) : Set (I → Space S) :=
  {x | ∃ f : Bundle S I, (∀ n w, f n w ∈ P n) ∧ vector S I f = x}

def residue (P : Label S I) (f : Bundle S I) (n : ℕ) (w : Ω S n) :=
  QuotientAddGroup.mk' (P n) (f n w)

lemma residue_eq (P : Label S I) (f : Bundle S I) (n : ℕ) (w v : Ω S n) :
    residue P f n w = residue P f n v ↔ f n w - f n v ∈ P n :=
  QuotientAddGroup.eq_iff_sub_mem

lemma hat_zero (P : Label S I) : 0 ∈ hat P :=
  ⟨0,fun n _ => (P n).zero_mem,map_zero _⟩

lemma hat_add (P : Label S I) {x y} (hx : x ∈ hat P) (hy : y ∈ hat P) :
    x+y ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨f+g, fun n w => (P n).add_mem (hf n w) (hg n w), map_add _ _ _⟩

lemma hat_sub (P : Label S I) {x y} (hx : x ∈ hat P) (hy : y ∈ hat P) :
    x-y ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨f-g, fun n w => (P n).sub_mem (hf n w) (hg n w), map_sub _ _ _⟩

lemma hat_top (S : System) (I : Type) : hat (⊤ : Label S I) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨f,rfl⟩ := vector_onto S I x
  exact ⟨f,fun _ _ => trivial,rfl⟩

lemma size_joint (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    [Fintype I] (f : A → I → B) :
    size E (range f) ≤ ∑ i, size E (range fun x => f x i) := by
  let φ : range f → (i : I) → range (fun x => f x i) :=
    fun b i => ⟨b.val i, by obtain ⟨x,hx⟩ := b.property; exact ⟨x,congrFun hx i⟩⟩
  have hin : Injective φ := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  rw [← size_pi]
  exact size_le E (Nat.card_le_card_of_injective _ hin)

variable [Fintype I]

lemma vector_zero (f : Bundle S I) : vector S I f = 0 ↔ Tiny S f := by
  constructor
  · intro h
    let g := fun i n (w : Ω S n) => f n w i
    have ht (i : I) : Tiny S (g i) := (realizes_zero S _).mp (congrFun h i)
    have hu := tendsto_finsetSum (f := fun i => cost S (g i)) (a := fun _ => (0 : ℝ))
      Finset.univ (fun i _ => ht i)
    rw [Finset.sum_const_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => size_nonneg _ _) (fun n => size_joint _ (f n))
  · intro hf
    ext i
    apply (realizes_zero S _).mpr
    exact hf.observe (fun n x y h => congrFun h i)

theorem mem_hat (P : Label S I) (f : Bundle S I) :
    vector S I f ∈ hat P ↔ Tiny S (residue P f) := by
  constructor
  · rintro ⟨g,hg,he⟩
    have hh : Tiny S (f-g) := (vector_zero _).mp (by rw [map_sub, he, sub_self])
    apply hh.observe
    intro n x y h
    apply (residue_eq P f n _ _).mpr
    change f n x - g n x = f n y - g n y at h
    rw [show f n x - f n y = g n x - g n y by
      rw [sub_eq_sub_iff_add_eq_add] at *
      exact h.trans (add_comm ..)]
    exact (P n).sub_mem (hg n x) (hg n y)
  · intro h
    let pick (n) := surjInv (QuotientAddGroup.mk'_surjective (P n))
    let g : Bundle S I := fun n w => pick n (residue P f n w)
    have hg : Tiny S g := h.observe (fun n x y he => congrArg (pick n) he)
    refine ⟨f-g,?_,by rw [map_sub,(vector_zero _).mpr hg,sub_zero]⟩
    intro n w
    change f n w - g n w ∈ P n
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    exact (rightInverse_surjInv (QuotientAddGroup.mk'_surjective (P n))
      (residue P f n w)).symm

lemma hat_inf (P Q : Label S I) : hat (P ⊓ Q) = hat P ∩ hat Q := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,fun n w => (hf n w).1,rfl⟩,⟨f,fun n w => (hf n w).2,rfl⟩⟩
  obtain ⟨f,rfl⟩ := vector_onto S I x
  rw [mem_inter_iff, mem_hat, mem_hat, mem_hat]
  rintro ⟨hp,hq⟩
  apply hp.pair hq
  intro n x y h k
  exact (residue_eq ..).mpr ⟨(residue_eq ..).mp h,(residue_eq ..).mp k⟩

def stage (P : Label S I) (n : ℕ) := size (S.V n) (P n)

def dim (P : Label S I) := limUnder (along S) (stage P)

lemma stage_bound (P : Label S I) (n) : stage P n ≤ Fintype.card I :=
  (size_sub (S.V n) (P n)).trans_eq (size_power _ _)

lemma dim_tendsto (P : Label S I) : Tendsto (stage P) (along S) (𝓝 (dim P)) :=
  bounded_limit S (fun _ => size_nonneg _ _) (stage_bound P)

lemma dim_nonneg (P : Label S I) : 0 ≤ dim P :=
  ge_of_tendsto' (dim_tendsto P) (fun _ => size_nonneg _ _)

lemma dim_bound (P : Label S I) : dim P ≤ Fintype.card I :=
  le_of_tendsto' (dim_tendsto P) (stage_bound P)

lemma stage_mono {P Q : Label S I} (h : P ≤ Q) (n) : stage P n ≤ stage Q n :=
  size_le _ (Nat.card_le_card_of_injective (Set.inclusion (h n))
    (Set.inclusion_injective (h n)))

lemma dim_mono {P Q : Label S I} (h : P ≤ Q) : dim P ≤ dim Q :=
  le_of_tendsto_of_tendsto' (dim_tendsto P) (dim_tendsto Q) (stage_mono h)

section
variable [AddCommGroup A] [Finite A]

def cosets (P Q : AddSubgroup A) := (QuotientAddGroup.mk' Q).comp P.subtype

lemma size_cosets (E : Type) (P Q : AddSubgroup A) :
    size E (cosets P Q).range = size E P - size E ↥(P ⊓ Q) := by
  let e : (cosets P Q).ker ≃ ↥(P ⊓ Q) :=
    { toFun := fun y => ⟨y.val.val, y.val.property,
          (QuotientAddGroup.eq_zero_iff _).mp y.property⟩
      invFun := fun y => ⟨⟨y.val,y.property.1⟩,
          (QuotientAddGroup.eq_zero_iff _).mpr y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact eq_sub_of_add_eq ((congrArg (size E (cosets P Q).range + ·)
    (size_congr E e).symm).trans (size_map E (cosets P Q)).symm)

end

def spread (P Q : Label S I) (n : ℕ) : ℝ := stage P n - stage (P ⊓ Q) n

lemma cost_upper {P : Label S I} (Q : Label S I) {f : Bundle S I}
    (n : ℕ) (h : ∀ w, f n w ∈ P n) :
    cost S (residue Q f) n ≤ spread P Q n := by
  have hh : range (residue Q f n) ⊆ ((cosets (P n) (Q n)).range : Set _) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨⟨f n w,h w⟩,rfl⟩
  change _ ≤ size (S.V n) (P n) - size (S.V n) ↥(P n ⊓ Q n)
  rw [← size_cosets]
  exact size_le _ (Nat.card_le_card_of_injective _ (Set.inclusion_injective hh))

lemma cost_equal {P : Label S I} (Q : Label S I) {f : Bundle S I}
    (n : ℕ) (h : range (f n) = (P n : Set _)) :
    cost S (residue Q f) n = spread P Q n := by
  have hh : range (residue Q f n) = ((cosets (P n) (Q n)).range : Set _) := by
    ext b
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨⟨f n w,h.subset (mem_range_self w)⟩,rfl⟩
    rintro ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := h.symm.subset y.property
    exact ⟨w, congrArg (QuotientAddGroup.mk' _) hw⟩
  unfold cost
  rw [hh]
  exact size_cosets _ _ _

lemma cover_inclusion (P Q : Label S I) {f : Bundle S I}
    (sur : ∀ᶠ n in along S, range (f n) = (P n : Set _))
    (h : vector S I f ∈ hat Q) : dim P = dim (P ⊓ Q) := by
  have h₀ := (mem_hat Q f).mp h
  have h₁ : Tendsto (spread P Q) (along S) (𝓝 0) :=
    Tendsto.congr' (sur.mono fun n hn => cost_equal Q n hn) h₀
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q))) h₁)

lemma hat_le_of_dim (P Q : Label S I) (h : dim P = dim (P ⊓ Q)) : hat P ⊆ hat Q := by
  rintro _ ⟨f,hf,rfl⟩
  have ht := (dim_tendsto P).sub (dim_tendsto (P ⊓ Q))
  rw [h,sub_self] at ht
  exact (mem_hat _ _).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ => size_nonneg _ _) (fun n => cost_upper Q n (hf n)))

lemma enumerate (P : Label S I) : ∃ f : Bundle S I, (∀ n w, f n w ∈ P n) ∧
    ∀ᶠ n in along S, range (f n) = (P n : Set _) := by
  classical
  have get (n : ℕ) : ∃ f : Ω S n → I → S.V n, (∀ w, f w ∈ P n) ∧
      (Fintype.card I ≤ n → range f = (P n : Set _)) := by
    by_cases h : Fintype.card I ≤ n
    · let e : I ↪ Fin (n + 1) :=
        (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb (Nat.le_succ_of_le h))
      let f := fun w : Ω S n => if w ∘ e ∈ P n then w ∘ e else 0
      refine ⟨f, fun w => ?_,fun _ => ?_⟩
      · unfold f
        split_ifs
        · assumption
        exact (P n).zero_mem
      apply Set.Subset.antisymm
      · rintro _ ⟨w,rfl⟩
        unfold f
        split_ifs
        · assumption
        exact (P n).zero_mem
      intro y hy
      refine ⟨extend e y 0, ?_⟩
      have he : extend e y 0 ∘ e = y := funext fun i => e.injective.extend_apply ..
      change y ∈ P n at hy
      simp only [f,he,ite_eq_left hy]
    exact ⟨0,fun _ => (P n).zero_mem,fun h' => (h h').elim⟩
  choose f hf he using get
  exact ⟨f,hf,(eventually_ge_atTop (Fintype.card I) |>.filter_mono S.cofinal).mono he⟩

theorem hat_subset (P Q : Label S I) :
    hat P ⊆ hat Q ↔ dim P = dim (P ⊓ Q) := by
  refine ⟨fun h => ?_,hat_le_of_dim _ _⟩
  obtain ⟨f,hf,hs⟩ := enumerate P
  exact cover_inclusion P Q hs (h ⟨f,hf,rfl⟩)

lemma dim_mono_hat {P Q : Label S I} (h : hat P ⊆ hat Q) : dim P ≤ dim Q :=
  ((hat_subset _ _).mp h).trans_le (dim_mono inf_le_right)

theorem dim_eq_hat {P Q : Label S I} (h : hat P = hat Q) : dim P = dim Q :=
  le_antisymm (dim_mono_hat h.subset) (dim_mono_hat h.symm.subset)

theorem dim_strict {P Q : Label S I} (h : hat P ⊆ hat Q) (hne : hat P ≠ hat Q) :
    dim P < dim Q := by
  refine lt_of_le_of_ne (dim_mono_hat h) ?_
  intro he
  apply hne
  apply Set.Subset.antisymm h
  rw [hat_subset, inf_comm, ← (hat_subset _ _).mp h]
  exact he.symm

#print axioms mem_hat
#print axioms hat_subset
#print axioms dim_strict
#print axioms hat_inf

end Graviterra.Hat

end
end HatLabel

section HatMaps

/-!
# Graviterra — arithmetic hats under projections, products and inverse images

A stage map induces a map of quotients when its action on representatives
agrees with the displayed operation. Exact inverse images use tiny coset
membership. Exact images simply lift representatives. Finite-stage counting
gives the limiting rank identities.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Function Set
open scoped Topology

variable {S : System} {I J : Type}

def Named (X : Set (I → Space S)) : Prop := ∃ P : Label S I, hat P = X

def un (P : Label S Unit) : Set (Space S) := {v | (fun _ => v) ∈ hat P}

def Single (X : Set (Space S)) : Prop := ∃ P : Label S Unit, un P = X

open scoped Classical in
def rank (X : Set (I → Space S)) : ℝ := if h : Named X then dim h.choose else 0

def weight (X : Set (Space S)) : ℝ := rank {x : Unit → Space S | x () ∈ X}

theorem rank_hat [Fintype I] (P : Label S I) : rank (hat P) = dim P := by
  have h : Named (hat P) := ⟨P,rfl⟩
  rw [rank,dite_eq_left h]
  exact dim_eq_hat h.choose_spec

lemma un_equiv (P : Label S Unit) (x : Unit → Space S) :
    x () ∈ un P ↔ x ∈ hat P := Iff.rfl

lemma weight_un (P : Label S Unit) : weight (un P) = dim P :=
  rank_hat P

lemma un_inf (P Q : Label S Unit) : un (P ⊓ Q) = un P ∩ un Q := by
  unfold un
  rw [hat_inf]
  rfl

lemma un_strict {X Y : Set (Space S)} (hx : Single X) (hy : Single Y)
    (h : X ⊆ Y) (hne : X ≠ Y) : weight X < weight Y := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  rw [weight_un,weight_un]
  exact dim_strict (fun x hx => h (a := x ()) hx)
    (fun he => hne (by unfold un; rw [he]))

abbrev Maps (S : System) (I J : Type) := (n : ℕ) → (I → S.V n) →+ (J → S.V n)

def act (F : Maps S I J) (f : Bundle S I) : Bundle S J := fun n w => F n (f n w)

def Compatible (F : Maps S I J) (φ : (I → Space S) → J → Space S) : Prop :=
  ∀ f, φ (vector S I f) = vector S J (act F f)

def push (F : Maps S I J) (P : Label S I) : Label S J := fun n => (P n).map (F n)

def pull (F : Maps S I J) (Q : Label S J) : Label S I := fun n => (Q n).comap (F n)

theorem hat_push (F : Maps S I J) {φ} (h : Compatible F φ) (P : Label S I) :
    hat (push F P) = φ '' hat P := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    choose f hf he using fun n w => (show ∃ y ∈ P n, F n y = g n w from hg n w)
    exact ⟨vector S I f,⟨f,hf,rfl⟩,(h f).trans
      (congrArg (vector S J) (funext fun n => funext (he n)))⟩
  rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨act F f,fun n w => ⟨f n w,hf n w,rfl⟩,(h f).symm⟩

theorem hat_pull [Fintype I] [Fintype J] (F : Maps S I J) {φ}
    (h : Compatible F φ) (Q : Label S J) :
    hat (pull F Q) = φ ⁻¹' hat Q := by
  ext x
  obtain ⟨f,rfl⟩ := vector_onto S I x
  rw [mem_preimage,h,mem_hat,mem_hat]
  have e (n w v) : residue (pull F Q) f n w = residue (pull F Q) f n v ↔
      residue Q (act F f) n w = residue Q (act F f) n v := by
    rw [residue_eq,residue_eq]
    change F n (f n w - f n v) ∈ Q n ↔ F n (f n w) - F n (f n v) ∈ Q n
    rw [map_sub]
  exact ⟨fun ht => ht.observe fun n w v => (e n w v).mp,
    fun ht => ht.observe fun n w v => (e n w v).mpr⟩

def reindex (S : System) (a : J → I) : Maps S I J :=
  fun _ => { toFun := fun x => x ∘ a, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma reindex_ok (S : System) (a : J → I) :
    Compatible (reindex S a) (fun x => x ∘ a) := fun _ => rfl

def extendZero (S : System) (I J : Type) : Maps S J (I ⊕ J) :=
  fun n => {
    toFun := fun v => Sum.elim 0 v
    map_zero' := by ext i; cases i <;> rfl
    map_add' := by intros; ext i; cases i <;> simp }

lemma extendZero_ok (S : System) (I J : Type) :
    Compatible (extendZero S I J) (fun x => Sum.elim 0 x) := by
  intro f
  ext i
  cases i with
  | inr j => rfl
  | inl i => exact (map_zero (realize S)).symm

def restrict (F : Maps S I J) (P : Label S I) (n : ℕ) := (F n).comp (P n).subtype

lemma range_restrict (F : Maps S I J) (P : Label S I) (n) :
    (restrict F P n).range = push F P n := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.property,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨⟨y,hy⟩,rfl⟩

variable [Fintype I] [Fintype J]

lemma push_le (F : Maps S I J) (P : Label S I) : dim (push F P) ≤ dim P := by
  apply le_of_tendsto_of_tendsto' (dim_tendsto _) (dim_tendsto _)
  intro n
  have h := size_map (S.V n) (restrict F P n)
  rw [range_restrict] at h
  exact (le_add_of_nonneg_right (size_nonneg (S.V n) (restrict F P n).ker)).trans_eq h.symm

def fstLabel (P : Label S (I ⊕ J)) := push (reindex S Sum.inl) P

def sndLabel (P : Label S (I ⊕ J)) := push (reindex S Sum.inr) P

def kerLabel (P : Label S (I ⊕ J)) := pull (extendZero S I J) P

def kerEquiv (P : Label S (I ⊕ J)) (n : ℕ) :
    (restrict (reindex S Sum.inl) P n).ker ≃ kerLabel P n where
  toFun x := ⟨x.val.val ∘ Sum.inr, by
    have h : x.val.val ∘ Sum.inl = 0 := x.property
    have he : Sum.elim (0 : I → S.V n) (x.val.val ∘ Sum.inr) = x.val.val := by
      ext i
      cases i with
      | inl i => exact (congrFun h i).symm
      | inr j => rfl
    change Sum.elim (0 : I → S.V n) (x.val.val ∘ Sum.inr) ∈ P n
    rw [he]
    exact x.val.property⟩
  invFun y := ⟨⟨Sum.elim (0 : I → S.V n) y.val,y.property⟩,rfl⟩
  left_inv := by
    intro x
    have h : x.val.val ∘ Sum.inl = 0 := x.property
    apply Subtype.ext
    apply Subtype.ext
    ext i
    cases i with
    | inl i => exact (congrFun h i).symm
    | inr j => rfl
  right_inv := fun _ => rfl

theorem nullity (P : Label S (I ⊕ J)) : dim P = dim (fstLabel P) + dim (kerLabel P) := by
  apply tendsto_nhds_unique (dim_tendsto P)
  apply ((dim_tendsto (fstLabel P)).add (dim_tendsto (kerLabel P))).congr
  intro n
  have h := size_map (S.V n) (restrict (reindex S Sum.inl) P n)
  rw [range_restrict,size_congr _ (kerEquiv P n)] at h
  exact h.symm

def productLabel (P : J → Label S Unit) : Label S J := fun n =>
  { carrier := {x | ∀ j, (fun _ => x j) ∈ P j n}
    add_mem' := fun hx hy j => (P j n).add_mem (hx j) (hy j)
    zero_mem' := fun j => (P j n).zero_mem
    neg_mem' := fun hx j => (P j n).neg_mem (hx j) }

omit [Fintype J] in
lemma hat_product (P : J → Label S Unit) :
    hat (productLabel P) = {v | ∀ j, v j ∈ un (P j)} := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩ j
    exact ⟨(fun n w _ => f n w j),fun n w => hf n w j,rfl⟩
  intro hv
  choose f hf he using fun j => (show (fun _ : Unit => v j) ∈ hat (P j) from hv j)
  exact ⟨(fun n w j => f j n w ()),fun n w j => hf j n w,funext fun j => congrFun (he j) ()⟩

def productEquiv (P : J → Label S Unit) (n) : productLabel P n ≃ ((j : J) → P j n) where
  toFun x j := ⟨fun _ => x.val j,x.property j⟩
  invFun x := ⟨fun j => (x j).val (),fun j => (x j).property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem product_dim (P : J → Label S Unit) :
    dim (productLabel P) = ∑ j, dim (P j) := by
  apply tendsto_nhds_unique (dim_tendsto _)
  apply (tendsto_finsetSum (f := fun j => stage (P j)) Finset.univ
    (fun j _ => dim_tendsto (P j))).congr
  intro n
  exact ((size_congr _ (productEquiv P n)).trans (size_pi _ _)).symm

#print axioms hat_push
#print axioms hat_pull
#print axioms push_le
#print axioms nullity
#print axioms hat_product
#print axioms product_dim

end Graviterra.Hat

end
end HatMaps
