module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part05

@[expose] public section

section ScalarGaussian

/-!
# Graviterra — cubic exchange on the original exterior arithmetic space

The finite stages are the eight-dimensional exterior slots with the
original 2N⁴ scaling and any nonempty finite set of frame components.
The theorem works over any free ultrafilter and any separable old diagram
preserved by the two displayed maps. We also prove that a conjugator
to an ordinary scalar cannot preserve the full arithmetic table.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable Cubic Cardinal
open scoped Cardinal

lemma stage_exponent (N m : ℕ) (x : Stage N m) : (2^N : ℕ) • x = 0 := by
  induction m with
  | zero =>
    have e (y : ZMod (2^N)) : (2^N : ℕ) • y = 0 := by
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    exact e x
  | succ m ih =>
    exact Prod.ext (Prod.ext (Prod.ext (ih _) (ih _)) (Prod.ext (ih _) (ih _)))
      (Prod.ext (Prod.ext (ih _) (ih _)) (Prod.ext (ih _) (ih _)))

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev model := gaussian I u hu
abbrev V := Space (model I u hu)

def dyadic : Dyadic.Alphabet (model I u hu) where
  depth := depth
  exponent n := by
    apply AddMonoidHom.ext
    intro x
    exact funext fun i => stage_exponent (depth n) (slots n) (x i)
  good := regular_int _ _ (regular I u hu)

def action := Dyadic.ordinary (dyadic I u hu)
@[implicit_reducible] def scalars : Module ℚ (V I u hu) := rational _ (dyadic I u hu).good

lemma noncentral_aux {S : Hat.System} (D : Dyadic.Alphabet S) (T : Operators S)
    (reg : Regular S T) (L : AddMonoid.End (Space S)) (bij : Bijective L)
    (eq : L * liftEnd S T = (liftEnd S T)^3 * L) :
    ∃ x, L (liftEnd S T x) ≠ liftEnd S T (L x) := by
  let : Nontrivial (Space S) := Cardinal.one_lt_iff_nontrivial.mp (by
    rw [card_space]
    exact one_lt_aleph0.trans aleph0_lt_continuum)
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  have hf := mixed_family D T reg
  have neq : (Sum.inr 1 : ℕ ⊕ ℕ) ≠ .inr 0 := by decide
  refine ⟨x,fun h => hx ?_⟩
  have big : (liftEnd S T ^ 3) (L x) = liftEnd S T (L x) :=
    (DFunLike.congr_fun eq x).symm.trans h
  have small : L x = 0 := by
    apply hf.sep _ _ neq
    change (liftEnd S T ^ (3^1)) (L x) = (liftEnd S T ^ (3^0)) (L x)
    rw [pow_one,pow_zero,pow_one]
    exact big
  exact bij.1 (small.trans L.map_zero.symm)

theorem shear_not_central :
    ∃ x, cuber I u hu (shear I u hu x) ≠ shear I u hu (cuber I u hu x) :=
  noncentral_aux (dyadic I u hu) (stageShear I u hu) (regular I u hu)
    (cuber I u hu) (cuber_bijective I u hu) (cuber_shear I u hu)

def arithmeticOperators : Set (V I u hu → V I u hu) :=
  {T | (ambient (model I u hu)).alg.has (ScalarTerms.graph T)}

theorem obstruction (c : Dyadic.Field2) (g : V I u hu ≃ V I u hu)
    (conj : ∀ x, g (shear I u hu x) = action I u hu c (g x)) :
    ¬ ∀ T ∈ arithmeticOperators I u hu, g ∘ T ∘ g.symm ∈ arithmeticOperators I u hu :=
  ScalarExchange.obstruction (arithmeticOperators I u hu) (shear I u hu)
    (action I u hu c) (cuber I u hu) g (shear_not_central I u hu)
    (has_graph _ (stageCube I u hu))
    (fun _ ht x => (Dyadic.ordinary_central (dyadic I u hu) c ht x).symm) conj

theorem exchange [Module ℚ (V I u hu)] (D : Old (V I u hu))
    (old : InAmbient (ambient (model I u hu)) D)
    (sep : ScalarTable.Dense (ranked (model I u hu)) D)
    (lin : WithLinear D ℚ)
    (keep : Preserves D (shear I u hu)) (over : Preserves D (cuber I u hu)) :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      ScalarTable.Conjugate ℚ D (shear I u hu) (action I u hu c) ∧
      ScalarTable.Swap ℚ D (shear I u hu) (action I u hu c) := by
  have h := setup (dyadic I u hu) _ _ old (regular I u hu) (cuber_bijective I u hu)
    (cuber_shear I u hu) keep over
  have result := direct h ℚ sep lin aleph0_lt_continuum (space_sum (model I u hu))
  have e : Cubic.orbit (shear I u hu) 0 = shear I u hu := by simp [Cubic.orbit]
  change ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      ScalarTable.Conjugate ℚ D (Cubic.orbit (shear I u hu) 0) (action I u hu c) ∧
      ScalarTable.Swap ℚ D (Cubic.orbit (shear I u hu) 0) (action I u hu c) at result
  rwa [e] at result

#print axioms dyadic
#print axioms shear_not_central
#print axioms obstruction
#print axioms exchange

end Graviterra.Gaussian
end

end ScalarGaussian

section ShearWords

/-!
# Graviterra — tensor matrices on exterior words

The slot basis has two choices for each of three binary coordinates. An arbitrary
invertible matrix of basis change is allowed. A matrix congruent to the identity
modulo two has no tensor entries crossing N changed slots over ℤ/(2^N).
-/

noncomputable section
namespace Graviterra.Shear
open Matrix Finset

abbrev Site := Bool × Bool × Bool
abbrev Word (m : ℕ) := Fin m → Site
abbrev R (N : ℕ) := ZMod (2^N)
abbrev Mat (N : ℕ) := Matrix Site Site (R N)
abbrev Coords (N m : ℕ) := Word m → R N

variable {N m : ℕ}

@[simp] theorem card_site : Fintype.card Site = 8 := by
  simp [Site]

@[simp] theorem card_word (m : ℕ) : Fintype.card (Word m) = 8^m := by
  rw [Fintype.card_fun, Fintype.card_fin, card_site]

/-- The matrix of the tensor product in the word basis. -/
def tp (m : ℕ) (B : Mat N) : Matrix (Word m) (Word m) (R N) :=
  Matrix.of fun y x => ∏ i, B (y i) (x i)

@[simp] theorem tp_apply (B : Mat N) (y x : Word m) :
    tp m B y x = ∏ i, B (y i) (x i) := rfl

theorem tp_one (N m : ℕ) : tp m (1 : Mat N) = 1 := by
  ext y x
  rw [tp_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst x
    simp
  have h' : ∃ i, y i ≠ x i := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := h'
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem tp_mul (m : ℕ) (A B : Mat N) : tp m (A * B) = tp m A * tp m B := by
  ext y x
  rw [tp_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, tp_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)

/-- Action on the actual ZMod coordinate functions. -/
def run (m : ℕ) (B : Mat N) : AddMonoid.End (Coords N m) where
  toFun := (tp m B).mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

theorem run_apply (B : Mat N) (v : Coords N m) (y : Word m) :
    run m B v y = ∑ x, tp m B y x * v x := rfl

theorem run_mul (A B : Mat N) (v : Coords N m) :
    run m A (run m B v) = run m (A * B) v := by
  change tp m A *ᵥ (tp m B *ᵥ v) = tp m (A * B) *ᵥ v
  rw [tp_mul, Matrix.mulVec_mulVec]

theorem run_one (v : Coords N m) : run m 1 v = v := by
  change tp m (1 : Mat N) *ᵥ v = v
  rw [tp_one, Matrix.one_mulVec]

theorem run_zero_slots (B : Mat N) (v : Coords N 0) : run 0 B v = v := by
  have h : tp 0 B = 1 := by
    ext y x
    simp [tp_apply, Matrix.one_apply, Subsingleton.elim y x]
  change tp 0 B *ᵥ v = v
  rw [h, Matrix.one_mulVec]

theorem run_succ (B : Mat N) (v : Coords N (m+1)) (i : Site) (u : Word m) :
    run (m+1) B v (Fin.cons i u) =
      ∑ j, B i j * run m B (fun w => v (Fin.cons j w)) u := by
  rw [run_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Site)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [run_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  change tp (m+1) B (Fin.cons i u) (Fin.cons j w) * v (Fin.cons j w) =
    B i j * (tp m B u w * v (Fin.cons j w))
  simp [tp_apply, Fin.prod_univ_succ, mul_assoc]

/-- A slot operator of the form 1 + 2D. -/
def close (D : Mat N) : Mat N := 1 + (2 : R N) • D

theorem change_basis (B C D : Mat N) (h : B * C = 1) :
    close D * B = B * close (C * D * B) := by
  unfold close
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc, ← mul_assoc, h, one_mul]

def changed (y x : Word m) : Finset (Fin m) :=
  Finset.univ.filter fun i => y i ≠ x i

theorem tp_even (D : Mat N) (y x : Word m) :
    (2 : R N) ^ (changed y x).card ∣ tp m (close D) y x := by
  let s := changed y x
  let f : Fin m → R N := fun i => close D (y i) (x i)
  have h : (∏ _i ∈ s, (2 : R N)) ∣ ∏ i ∈ s, f i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have hi' : y i ≠ x i := (Finset.mem_filter.mp hi).2
    simp [f, close, Matrix.one_apply, hi']
  rw [Finset.prod_const] at h
  exact h.trans ⟨∏ i ∈ Finset.univ \ s, f i, by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ s)]; rfl⟩

/-- Each slot at which the input and output words differ costs a factor two.
At depth N the product therefore vanishes after N such changes. -/
theorem tp_far (D : Mat N) {y x : Word m} (h : N ≤ (changed y x).card) :
    tp m (close D) y x = 0 := by
  have h' := (pow_dvd_pow (2 : R N) h).trans (tp_even D y x)
  have hz : (2 : R N)^N = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^N)
  rwa [hz, zero_dvd_iff] at h'

#print axioms tp_mul
#print axioms run_succ
#print axioms change_basis
#print axioms tp_far

end Graviterra.Shear
end

end ShearWords

section ShearBasis

/-!
# Graviterra — a common coordinate map for the rank and filtration arguments

Both calculations concern the very same additive operator. The binary tree in
the rank recursion is identified with functions on words. Its successive pairs
of coordinates encode the choices of r, active plane and f in the ordered
exterior monomial basis of ShearStage.
-/

noncomputable section
namespace Graviterra.Shear
open Matrix Finset
variable {N m : ℕ} {V : Type*} [AddCommGroup V]

/-- Coordinate of an exterior slot in its paired order. -/
def pick (i : Site) (x : Oct V) : V :=
  let h := if i.1 then x.2 else x.1
  let p := if i.2.1 then h.2 else h.1
  if i.2.2 then p.2 else p.1

@[simp] theorem pick_zero (i : Site) : pick i (0 : Oct V) = 0 := by
  rcases i with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl

@[simp] theorem pick_add (i : Site) (x y : Oct V) :
    pick i (x+y) = pick i x + pick i y := by
  rcases i with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl

omit [AddCommGroup V] in
theorem pick_ext {x y : Oct V} (h : ∀ i, pick i x = pick i y) : x = y := by
  exact Prod.ext
    (Prod.ext
      (Prod.ext (h (false,false,false)) (h (false,false,true)))
      (Prod.ext (h (false,true,false)) (h (false,true,true))))
    (Prod.ext
      (Prod.ext (h (true,false,false)) (h (true,false,true)))
      (Prod.ext (h (true,true,false)) (h (true,true,true))))

def liftRead (g : V →+ Coords N m) : Oct V →+ Coords N (m+1) where
  toFun x := fun w => g (pick (w 0) x) (Fin.tail w)
  map_zero' := by funext w; simp
  map_add' x y := by funext w; simp

def read (N : ℕ) : (m : ℕ) → Stage N m →+ Coords N m
  | 0 => { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  | m+1 => liftRead (read N m)

theorem read_cons (x : Stage N (m+1)) (i : Site) (w : Word m) :
    read N (m+1) x (Fin.cons i w) = read N m (pick (V := Stage N m) i x) w := by
  change read N m (pick ((Fin.cons i w : Word (m+1)) 0) x) (Fin.tail (α := fun _ : Fin (m+1) => Site) (Fin.cons i w)) = _
  rw [Fin.cons_zero, Fin.tail_cons]

theorem read_injective (N m : ℕ) : Function.Injective (read N m) := by
  induction m with
  | zero => exact fun _ _ h => congrFun h (Fin.elim0)
  | succ m ih =>
    intro x y h
    refine pick_ext (V := Stage N m) fun i => ih ?_
    funext w
    rw [← read_cons, ← read_cons, h]

theorem read_bijective (N m : ℕ) : Function.Bijective (read N m) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨read_injective N m, ?_⟩
  rw [card_stage, Nat.card_fun, Nat.card_eq_fintype_card (α := Word m), card_word,
    Nat.card_zmod, pow_mul]

/-- The source of a shear entry in an active plane. -/
def low (i : Site) : Site := (i.1, i.2.1, false)

/-- The correction matrix with the factor 2 removed. -/
def increment (N : ℕ) (c d : ℤ) : Mat N :=
  Matrix.of fun i j =>
    if i.2.2 then
      (if i = j then (c : R N) else 0) +
        (if i.2.1 then if low i = j then (d : R N) else 0 else 0)
    else 0

theorem close_row (c d : ℤ) (i : Site) (f : Site → R N) :
    (∑ j, close (increment N c d) i j * f j) =
      if i.2.2 then (1 + 2*c) • f i +
        (if i.2.1 then (2*d) • f (low i) else 0) else f i := by
  by_cases hf : i.2.2
  · by_cases hp : i.2.1 <;>
      simp [close, increment, Matrix.one_apply, hf, hp, mul_add, add_mul, ite_mul,
        Finset.sum_add_distrib, mul_ite, zsmul_eq_mul]
    ring
  simp [close, increment, Matrix.one_apply, hf, ite_mul]

theorem pick_affine (A : AddMonoid.End V) (a b : ℤ) (x : Oct V) (i : Site) :
    pick i (affineSlot A a b x) =
      if i.2.2 then a • A (pick i x) +
        (if i.2.1 then b • A (pick (low i) x) else 0)
      else A (pick i x) := by
  rcases i with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    simp [pick, low, affineSlot, affineHalf, step] <;> rfl

/-- The coordinate formula for all congruence transports at once. -/
theorem read_T (N m : ℕ) (c d : ℤ) (x : Stage N m) :
    read N m (T N (1+2*c) (2*d) m x) =
      run m (close (increment N c d)) (read N m x) := by
  induction m with
  | zero => rw [run_zero_slots]; rfl
  | succ m ih =>
    funext w
    obtain ⟨i,w,rfl⟩ := Fin.exists_cons w
    · rw [read_cons, run_succ, close_row]
      have h (j : Site) :
          run m (close (increment N c d))
            (fun u => read N (m+1) x (Fin.cons j u)) w =
          read N m (T N (1+2*c) (2*d) m (pick (V := Stage N m) j x)) w := by
        simp only [read_cons]
        exact (congrFun (ih _) _).symm
      change read N m (pick i (affineSlot (T N (1+2*c) (2*d) m) (1+2*c) (2*d) x)) w = _
      erw [pick_affine]
      by_cases hf : i.2.2 <;> by_cases hp : i.2.1 <;>
        simp [hf, hp, h, map_zsmul]

theorem read_U (N m : ℕ) (x : Stage N m) :
    read N m (U N m x) = run m (close (increment N 0 1)) (read N m x) := by
  simpa only [mul_zero, add_zero, mul_one, T_U] using read_T N m 0 1 x

theorem read_L (N m : ℕ) (x : Stage N m) :
    read N m (L N m x) = run m (close (increment N 1 0)) (read N m x) := by
  simpa only [show (1:ℤ)+2*1 = 3 by rfl, mul_zero, L] using read_T N m 1 0 x

#print axioms read_bijective
#print axioms read_T
#print axioms read_U
#print axioms read_L

end Graviterra.Shear
end

end ShearBasis

section ShearStrip

/-!
# Graviterra — a uniform boundary estimate for three weighted readings

Choose a coordinate having largest absolute weight, and orient it increasingly.
With the other two coordinates fixed, the score varies by this constant increment
as the number of occupied slots changes. In a strip of width 3N increments its
count is determined by its residue modulo 3N. Encoding each fixed-size subset by
a central-binomial alphabet gives a direct estimate, with no probability axiom.
-/

noncomputable section
namespace Graviterra.Shear
open Finset

/-- The square estimate from Graviterra's earlier SevenClosure.central,
included here so the isolated replay needs no external local modules. -/
theorem central_square (h : ℕ) :
    (2*h+1) * h.centralBinom^2 ≤ 16^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (h+1)^2 by positivity)
    calc
      _ = (2*h+3) * ((h+1)*(h+1).centralBinom)^2 := by ring
      _ = (4*((2*h+3)*(2*h+1))) * ((2*h+1)*h.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16*(h+1)^2) * (16^h) := by
        apply Nat.mul_le_mul _ ih
        nlinarith
      _ = _ := by ring

theorem central_scale (N : ℕ) : N^2 * (N^4).centralBinom ≤ 2^(2*N^4) := by
  have hs : (N^2 * (N^4).centralBinom)^2 ≤ (2^(2*N^4))^2 := by
    calc
      _ = N^4 * (N^4).centralBinom^2 := by ring
      _ ≤ (2*N^4+1) * (N^4).centralBinom^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 16^(N^4) := central_square _
      _ = _ := by rw [pow_mul, ← pow_mul, Nat.mul_comm (N^4), pow_mul]; rfl
  by_contra! h
  exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide))

abbrev Color := Bool × Bool

/-- General form after choosing the dominant bit. This also permits a
constant score and arbitrary relabelings of the eight monomials. -/
structure Score where
  orient : Site ≃ Site
  gap : ℝ
  rest : Color → ℝ
  nonneg : 0 ≤ gap
  osc : ∀ x y, rest x ≤ rest y + 2*gap

namespace Score
variable (s : Score) {m : ℕ}

def site (x : Site) : ℝ :=
  (if (s.orient x).1 then s.gap else 0) + s.rest (s.orient x).2

def value (x : Word m) : ℝ := ∑ i, s.site (x i)

def bits (x : Word m) : Finset (Fin m) := univ.filter fun i => (s.orient (x i)).1

def colors (x : Word m) : Fin m → Color := fun i => (s.orient (x i)).2

lemma site_le (x y : Site) : s.site x ≤ s.site y + 3*s.gap := by
  unfold site
  split_ifs <;> linarith only [s.nonneg, s.osc (s.orient x).2 (s.orient y).2]

lemma value_le (y x : Word m) {N : ℕ} (h : (changed y x).card ≤ N) :
    s.value x ≤ s.value y + (3*N : ℕ) * s.gap := by
  have hle (i : Fin m) :
      s.site (x i) - s.site (y i) ≤ if y i ≠ x i then 3 * s.gap else 0 := by
    split
    · exact sub_le_iff_le_add'.mpr (s.site_le _ _)
    · rename_i e; simp [not_ne_iff.mp e]
  have hsum := Finset.sum_le_sum (s := univ) (fun i _ => hle i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  change s.value x - s.value y ≤ ((changed y x).card : ℝ) * (3 * s.gap) at hsum
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : ((changed y x).card : ℝ) ≤ N)
    s.nonneg
  push_cast
  linarith only [hn, hsum]

lemma value_eq (x : Word m) :
    s.value x = ((s.bits x).card : ℝ) * s.gap + ∑ i, s.rest (s.colors x i) := by
  simp only [value, site, colors, bits, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

lemma ext_word {x y : Word m} (hc : s.colors x = s.colors y) (hb : s.bits x = s.bits y) :
    x = y := by
  funext i
  apply s.orient.injective
  refine Prod.ext ?_ (congrFun hc i)
  have h : i ∈ s.bits x ↔ i ∈ s.bits y := by rw [hb]
  exact Bool.eq_iff_iff.mpr (by simpa only [bits, Finset.mem_filter, Finset.mem_univ, true_and] using h)

/-- The boundary strip for upper-step convention. -/
abbrev Band (s : Score) (m N : ℕ) (t : ℝ) :=
  {x : Word m // t ≤ s.value x ∧ s.value x < t + (3*N : ℕ) * s.gap}

variable {N : ℕ} {t : ℝ}

lemma count_lt (x y : s.Band m N t) (hc : s.colors x.val = s.colors y.val) :
    (s.bits x.val).card < (s.bits y.val).card + 3*N := by
  by_contra! h
  have h' := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h : (((s.bits y.val).card + 3*N : ℕ) : ℝ) ≤ (s.bits x.val).card) s.nonneg
  rw [Nat.cast_add] at h'
  have lo := y.property.1
  have hi := x.property.2
  rw [value_eq] at lo
  rw [value_eq, hc] at hi
  linarith only [lo, hi, h']

lemma count_eq (x y : s.Band m N t) (hc : s.colors x.val = s.colors y.val)
    (hr : (s.bits x.val).card ≡ (s.bits y.val).card [MOD 3*N]) :
    (s.bits x.val).card = (s.bits y.val).card :=
  le_antisymm (hr.le_of_lt_add (s.count_lt x y hc))
    (hr.symm.le_of_lt_add (s.count_lt y x hc.symm))

end Score

section
variable {h : ℕ}

/-- Inject each fixed-cardinality layer into an alphabet of central-binomial size. -/
def encodeLayer (h k : ℕ) :
    (univ : Finset (Fin (2*h))).powersetCard k ↪ Fin h.centralBinom := by
  refine Classical.choice (Function.Embedding.nonempty_of_card_le ?_)
  rw [Fintype.card_coe, Fintype.card_fin, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_le_centralBinom _ _

def layer (x : Finset (Fin (2*h))) : Fin h.centralBinom :=
  encodeLayer h x.card ⟨x, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

theorem layer_inj {x y : Finset (Fin (2*h))} (hc : x.card = y.card) (he : layer x = layer y) :
    x = y := by
  have aux (k : ℕ) (x y : Finset (Fin (2*h))) (hx : x.card = k) (hy : y.card = k)
      (e : layer x = layer y) : x = y := by
    have lift (z : Finset (Fin (2*h))) (hz : z.card = k) :
        layer z = encodeLayer h k ⟨z, mem_powersetCard.mpr ⟨subset_univ _, hz⟩⟩ := by
      cases hz
      rfl
    rw [lift x hx, lift y hy] at e
    exact congrArg Subtype.val ((encodeLayer h k).injective e)
  exact aux _ x y hc rfl he

end

namespace Score

theorem band_card (s : Score) (h : ℕ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    Nat.card (s.Band (2*h) N t) ≤ 4^(2*h) * (3*N * h.centralBinom) := by
  let f : s.Band (2*h) N t → (Fin (2*h) → Color) × Fin (3*N) × Fin h.centralBinom :=
    fun x => (s.colors x.val, ⟨(s.bits x.val).card % (3*N), Nat.mod_lt _ (by positivity)⟩,
      layer (s.bits x.val))
  have inj : Function.Injective f := by
    intro x y e
    have hc : s.colors x.val = s.colors y.val := congrArg Prod.fst e
    have hr : (s.bits x.val).card ≡ (s.bits y.val).card [MOD 3*N] :=
      congrArg (fun z : (Fin (2*h) → Color) × Fin (3*N) × Fin h.centralBinom => z.2.1.val) e
    have he : layer (s.bits x.val) = layer (s.bits y.val) := congrArg (fun z => z.2.2) e
    exact Subtype.ext (s.ext_word hc (layer_inj (s.count_eq x y hc hr) he))
  have cc : Nat.card Color = 4 := by simp [Color, Nat.card_eq_fintype_card]
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, cc] using
    Nat.card_le_card_of_injective f inj

/-- At the original two scales, at most 3/N of all word coordinates lie
in the boundary strip, uniformly in the orientation, weights and threshold. -/
theorem strip (s : Score) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    N * Nat.card (s.Band (2*N^4) N t) ≤ 3 * 8^(2*N^4) := by
  calc
    _ ≤ N * (4^(2*N^4) * (3*N * (N^4).centralBinom)) :=
      Nat.mul_le_mul_left _ (s.band_card (N^4) hN t)
    _ = 3 * (4^(2*N^4) * (N^2 * (N^4).centralBinom)) := by ring
    _ ≤ 3 * (4^(2*N^4) * 2^(2*N^4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (central_scale N))
    _ = _ := by rw [← mul_pow]; norm_num

end Score

#print axioms central_scale
#print axioms Score.value_le
#print axioms Score.count_eq
#print axioms Score.strip

end Graviterra.Shear
end

end ShearStrip

section ShearWeights

/-!
# Graviterra — all real weighted signed readings fit the boundary argument

The bit with greatest absolute weight is placed first. Its orientation absorbs
the sign, and the remaining two weights have combined oscillation bounded by
twice the dominant step. No discreteness or nondegeneracy is imposed.
-/

noncomputable section
namespace Graviterra.Shear

def signed (a : ℝ) (x : Bool) : ℝ := if x then a else -a

def triple (a b c : ℝ) (x : Site) : ℝ :=
  signed a x.1 + signed b x.2.1 + signed c x.2.2

lemma signed_osc (a : ℝ) (x y : Bool) : signed a x ≤ signed a y + 2*|a| := by
  cases x <;> cases y <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [le_abs_self a, neg_le_abs a]

def flipFirst : Site ≃ Site where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

def swapFirst : Site ≃ Site where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swapLast : Site ≃ Site where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dominant (a b c : ℝ) (hb : |b| ≤ |a|) (hc : |c| ≤ |a|) :
    ∃ s : Score, ∀ x, s.site x = triple a b c x := by
  let e := if 0 ≤ a then Equiv.refl Site else flipFirst
  refine ⟨{ orient := e
            gap := 2*|a|
            rest := fun z => -|a| + signed b z.1 + signed c z.2
            nonneg := by positivity
            osc := ?_ }, ?_⟩
  · intro x y
    linarith only [hb, hc, signed_osc b x.1 y.1, signed_osc c x.2 y.2]
  intro x
  rcases x with ⟨(_|_),v,w⟩ <;> by_cases h : 0 ≤ a
  · simp [e, h, Score.site, triple, signed, abs_of_nonneg h]
  · simp [e, h, Score.site, triple, signed, flipFirst, abs_of_neg (lt_of_not_ge h)]
    ring
  · simp [e, h, Score.site, triple, signed, abs_of_nonneg h]
    ring
  · simp [e, h, Score.site, triple, signed, flipFirst, abs_of_neg (lt_of_not_ge h)]

def prelabel (s : Score) (e : Site ≃ Site) : Score :=
  { s with orient := e.trans s.orient }

theorem weighted_exists (a b c : ℝ) :
    ∃ s : Score, ∀ x, s.site x = triple a b c x := by
  have tab : |b| ≤ |a| ∧ |c| ≤ |a| ∨ |a| ≤ |b| ∧ |c| ≤ |b| ∨
      |a| ≤ |c| ∧ |b| ≤ |c| := by
    rcases le_total |b| |a| with h | h
    · rcases le_total |c| |a| with k | k
      · exact .inl ⟨h,k⟩
      · exact .inr (.inr ⟨k,h.trans k⟩)
    rcases le_total |c| |b| with k | k
    · exact .inr (.inl ⟨h,k⟩)
    · exact .inr (.inr ⟨h.trans k,k⟩)
  rcases tab with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact dominant _ _ _ h k
  · obtain ⟨s,hs⟩ := dominant b a c h k
    refine ⟨prelabel s swapFirst, fun x => ?_⟩
    change s.site (swapFirst x) = _
    rw [hs]
    simp [triple, swapFirst, add_comm]
  · obtain ⟨s,hs⟩ := dominant c b a k h
    refine ⟨prelabel s swapLast, fun x => ?_⟩
    change s.site (swapLast x) = _
    rw [hs]
    simp [triple, swapLast, add_comm, add_assoc]

def weighted (a b c : ℝ) : Score := (weighted_exists a b c).choose

@[simp] theorem weighted_site (a b c : ℝ) (x : Site) :
    (weighted a b c).site x = triple a b c x :=
  (weighted_exists a b c).choose_spec x

/-- Centered signed scores. Division by √m can instead be absorbed into
the weights or threshold. -/
theorem weighted_sum {m : ℕ} (a b c : ℝ) (w : Word m) :
    (weighted a b c).value w = ∑ i, triple a b c (w i) := by
  simp [Score.value]

#print axioms weighted_exists
#print axioms weighted_sum

end Graviterra.Shear
end

end ShearWeights

section ShearCuts

/-!
# Graviterra — weighted cuts and their finite transport error

Choose arbitrary invertible change-of-basis data and a score on the eight
exterior monomials. Membership in the cut asks that all coordinates below a
threshold vanish. Under a transport congruent to the identity modulo two,
the possible failure of membership is determined by the finite boundary
strip alone.
-/

noncomputable section
namespace Graviterra.Shear

variable {N m : ℕ}

/-- A basis matrix and its inverse, repeated on every tensor slot. -/
structure Frame (N : ℕ) where
  basis : Mat N
  dual : Mat N
  right : basis * dual = 1
  left : dual * basis = 1

/-- Each frame can be independently adapted to the requested reading. -/
structure Adapted (N m : ℕ) extends Frame N where
  score : Score
  threshold : ℝ

namespace Frame

def coords (F : Frame N) (m : ℕ) : Stage N m →+ Coords N m :=
  (run m F.dual).comp (read N m)

theorem coords_bijective (F : Frame N) (m : ℕ) : Function.Bijective (F.coords m) := by
  have h : Function.Bijective (run m F.dual) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨run m F.basis, fun x => by rw [run_mul, F.right, run_one],
        fun x => by rw [run_mul, F.left, run_one]⟩
  exact h.comp (read_bijective N m)

/-- Conjugating a 1+2D transport through an arbitrary adapted basis retains
the factor of two. -/
theorem transport (F : Frame N) (m : ℕ) (c d : ℤ) (x : Stage N m) :
    F.coords m (T N (1+2*c) (2*d) m x) =
      run m (close (F.dual * increment N c d * F.basis)) (F.coords m x) := by
  change run m F.dual (read N m _) =
    run m (close (F.dual * increment N c d * F.basis)) (run m F.dual (read N m x))
  rw [read_T, run_mul, run_mul]
  have h (D : Mat N) : F.dual * close D = close (F.dual * D * F.basis) * F.dual := by
    unfold close
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_assoc (F.dual * D), F.right, mul_one]
  rw [h]

end Frame

namespace Adapted
variable (F : Adapted N m)

/-- Upper score cut in the original additive group. -/
def upper : AddSubgroup (Stage N m) where
  carrier := {x | ∀ w, F.score.value w < F.threshold → F.coords m x w = 0}
  zero_mem' := by intro w _; simp
  add_mem' := by
    intro x y hx hy w hw
    rw [map_add, Pi.add_apply, hx w hw, hy w hw, zero_add]
  neg_mem' := by
    intro x hx w hw
    rw [map_neg, Pi.neg_apply, hx w hw, neg_zero]

abbrev Band := F.score.Band m N F.threshold
abbrev Record := F.Band → R N

/-- Projection onto the potentially troublesome entries. -/
def record (x : Stage N m) : F.Record := fun w => F.coords m x w.val

lemma safe_input {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) {w : Word m}
    (hw : F.score.value w < F.threshold + (3*N : ℕ) * F.score.gap) :
    F.coords m (x-y) w = 0 := by
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  by_cases h : F.score.value w < F.threshold
  · exact (hx w h).trans (hy w h).symm
  exact congrFun e ⟨w, le_of_not_gt h, hw⟩

/-- Words outside the strip either have zero input or cannot contribute
to an output below the threshold. -/
theorem transported_sub (c d : ℤ) {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) :
    T N (1+2*c) (2*d) m (x-y) ∈ F.upper := by
  intro w hw
  rw [Frame.transport, run_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : N ≤ (changed w v).card
  · rw [tp_far _ h, zero_mul]
  have hv := F.score.value_le w v (le_of_not_ge h)
  rw [F.safe_input hx hy e (hv.trans_lt (add_lt_add_left hw _)), mul_zero]

theorem shear_sub {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) : U N m (x-y) ∈ F.upper := by
  simpa only [mul_zero, add_zero, mul_one, T_U] using F.transported_sub 0 1 hx hy e

theorem cube_sub {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) : L N m (x-y) ∈ F.upper := by
  simpa only [show (1:ℤ)+2*1 = 3 by rfl, mul_zero, L] using F.transported_sub 1 0 hx hy e

end Adapted

#print axioms Frame.coords_bijective
#print axioms Frame.transport
#print axioms Adapted.transported_sub
#print axioms Adapted.shear_sub
#print axioms Adapted.cube_sub

end Graviterra.Shear
end

end ShearCuts

section ShearLength

/-!
# Graviterra — summing coordinate budgets over independent frame components

Cardinal bounds on sets of words translate exactly to normalized logarithmic
lengths in the original module product. This calculation applies to an arbitrary
finite number of frame components with unrelated bases and unrelated scores.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Topology Hat

variable {I E J : Type} [Fintype I] [Nonempty I] [Fintype J] {N m : ℕ}

/-- Recording selected coordinates of one copy costs their relative count
divided by the total number of frame components. -/
theorem size_coordinates (hE : Nat.card E = 2 ^ (N * 8^m)) (hN : 0 < N)
    (B : Type) [Finite B] :
    size (I → E) (B → R N) =
      (Nat.card B : ℝ) / 8^m / Fintype.card I := by
  unfold size
  rw [Nat.card_fun, Nat.card_fun, hE, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := I)]
  push_cast
  simp only [Real.log_pow]
  push_cast
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hi : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  field_simp

/-- Assemble all components and tuple coordinates. -/
theorem size_records [Finite E] [Nontrivial E]
    (hE : Nat.card E = 2 ^ (N * 8^m)) (hN : 0 < N)
    (B : I → Type) [∀ i, Finite (B i)] {r : ℝ}
    (hb : ∀ i, (Nat.card (B i) : ℝ) / 8^m ≤ r) :
    size (I → E) (J → (i : I) → B i → R N) ≤ Fintype.card J * r := by
  rw [size_pi _ (fun _ : J => (i : I) → B i → R N)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [size_pi _ (fun i : I => B i → R N)]
  have hi : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ _i : I, r / Fintype.card I := by
      apply Finset.sum_le_sum
      intro i _
      rw [size_coordinates hE hN]
      exact div_le_div_of_nonneg_right (hb i) hi.le
    _ = r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hi.ne']

theorem relative_strip (s : Score) (hN : 0 < N) (t : ℝ) :
    (Nat.card (s.Band (2*N^4) N t) : ℝ) / 8^(2*N^4) ≤ 3 / N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_div_iff₀ (by positivity) hn, mul_comm _ (N : ℝ)]
  exact_mod_cast s.strip hN t

/-- A version independent of the frame and tuple parameters. -/
theorem records_limit {E : ℕ → Type} [∀ n, Finite (E n)] [∀ n, Nontrivial (E n)]
    (hE : ∀ n, Nat.card (E n) = 2 ^ ((n+1) * 8^(2*(n+1)^4)))
    (s : ℕ → I → Score) (t : ℕ → I → ℝ) :
    Tendsto (fun n => size (I → E n)
      (J → (i : I) → (s n i).Band (2*(n+1)^4) (n+1) (t n i) → R (n+1)))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have upper : Tendsto (fun n : ℕ => (Fintype.card J : ℝ) * (3 / ((n+1:ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (3:ℝ))).div_atTop hn).const_mul (Fintype.card J : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => size_nonneg _ _) (fun n => ?_)
  apply size_records (hE n) (Nat.succ_pos _)
  exact fun i => relative_strip _ (Nat.succ_pos _) _

#print axioms size_coordinates
#print axioms size_records
#print axioms records_limit

end Graviterra.Shear
end

end ShearLength

section ShearTransport

/-!
# Graviterra — from a small finite boundary to setwise invariance of a hat

An operator acts on every coordinate. Suppose that equal boundary records
on two input tuples of a distinguished subgroup imply equal output cosets
modulo that same subgroup. If the record alphabet has negligible length
and all stage maps are injective, the hat is carried onto itself.
-/

noncomputable section
namespace Graviterra.Shear
open Function Filter Topology Hat

variable {S : Hat.System} {J : Type}

def tupleMap (J : Type) {A : Type} [AddCommGroup A] (f : AddMonoid.End A) :
    AddMonoid.End (J → A) where
  toFun x := fun i => f (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem tupleMap_inj (J : Type) {A : Type} [AddCommGroup A] {f : AddMonoid.End A}
    (hf : Injective f) : Injective (tupleMap J f) :=
  fun _ _ e => funext fun i => hf (congrFun e i)

def push (T : Operators S) (P : Label S J) : Label S J :=
  fun n => (P n).map (tupleMap J (T n))

theorem hat_push (T : Operators S) (P : Label S J) :
    hat (push T P) = (tupleMap J (liftEnd S T)) '' hat P := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hh (n) (w : Ω S n) : ∃ y ∈ P n, tupleMap J (T n) y = g n w := hg n w
    choose f hf he using hh
    refine ⟨vector S J f, ⟨f,hf,rfl⟩, ?_⟩
    have h : g = fun n w => tupleMap J (T n) (f n w) := funext fun n =>
      funext fun w => (he n w).symm
    rw [h]
    rfl
  rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨fun n w => tupleMap J (T n) (f n w), fun n w => ⟨f n w,hf n w,rfl⟩,rfl⟩

theorem dim_push (T : Operators S) (P : Label S J) (hi : ∀ n, Injective (T n)) :
    dim (push T P) = dim P := by
  have h : stage (push T P) = stage P := by
    funext n
    let f : P n → push T P n := fun x => ⟨tupleMap J (T n) x, x, x.property, rfl⟩
    have hf : Bijective f := by
      constructor
      · intro x y e
        exact Subtype.ext (tupleMap_inj J (hi n) (congrArg Subtype.val e))
      · rintro ⟨_,x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
    exact (size_congr _ (Equiv.ofBijective f hf)).symm
  rw [dim, h, dim]

/-- A single negligible record suffices, with no estimate required on inverse
transport. Strictness and rank preservation upgrade inclusion to equality. -/
theorem fixed_of_record [Fintype J] (T : Operators S) (P : Label S J)
    (hi : ∀ n, Injective (T n))
    {B : ℕ → Type} [∀ n, Finite (B n)]
    (f : ∀ n, (J → S.V n) → B n)
    (small : Tendsto (fun n => size (S.V n) (B n)) (along S) (𝓝 0))
    (record : ∀ n x y, x ∈ P n → y ∈ P n → f n x = f n y →
      tupleMap J (T n) (x-y) ∈ P n) :
    tupleMap J (liftEnd S T) '' hat P = hat P := by
  have sub : tupleMap J (liftEnd S T) '' hat P ⊆ hat P := by
    rintro _ ⟨_, ⟨g,hg,rfl⟩, rfl⟩
    let v : Bundle S J := fun n w => tupleMap J (T n) (g n w)
    change vector S J v ∈ hat P
    apply (mem_hat P v).mpr
    apply (tiny_range S (fun n w => f n (g n w)) small).observe
    intro n w z e
    rw [residue_eq]
    unfold v
    rw [← map_sub]
    exact record _ _ _ (hg n w) (hg n z) e
  rw [← hat_push] at sub ⊢
  by_contra ne
  exact (dim_strict sub ne).ne (dim_push T P hi)

#print axioms hat_push
#print axioms dim_push
#print axioms fixed_of_record

end Graviterra.Shear
end

end ShearTransport

section ShearHatCuts

/-!
# Graviterra — the literal weighted cuts on the original arithmetic function quotient

A specification can choose a different basis, real score and threshold on each
component at every depth. Both the shear and the map conjugating it to its cube
carry every such hat onto itself. Signed weighted readings are included via
Shear.weighted. There is no limiting boundary hypothesis in the theorem.
-/

noncomputable section
namespace Graviterra.Shear
open Function Filter Topology Hat

abbrev Cuts (I : Type) := (n : ℕ) → I → Adapted (depth n) (slots n)

variable {I : Type} (F : Cuts I) (J : Type)

def inputs (n : ℕ) : AddSubgroup (J → Alphabet I n) where
  carrier := {x | ∀ j i, x j i ∈ (F n i).upper}
  zero_mem' := fun _ _ => AddSubgroup.zero_mem _
  add_mem' := fun hx hy j i => (F _ i).upper.add_mem (hx j i) (hy j i)
  neg_mem' := fun hx j i => (F _ i).upper.neg_mem (hx j i)

abbrev Reports (n : ℕ) := J → (i : I) → (F n i).Record

def reports (n : ℕ) (x : J → Alphabet I n) : Reports F J n :=
  fun j i => (F n i).record (x j i)

variable [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

/-- Set J to Fin 1 for the unary score cut. Other arities give products. -/
def frameCut : Label (gaussian I u hu) J := inputs F J

variable [Fintype J]

theorem reports_tiny :
    Tendsto (fun n => size ((gaussian I u hu).V n) (Reports F J n))
      (along (gaussian I u hu)) (𝓝 0) :=
  (records_limit (E := Core) (J := J) (fun n => card_stage (depth n) (slots n))
    (fun n i => (F n i).score) (fun n i => (F n i).threshold)).mono_left hu

theorem fixed_frame_shear :
    tupleMap J (shear I u hu) '' hat (frameCut F J u hu) = hat (frameCut F J u hu) := by
  refine fixed_of_record (stageShear I u hu) (frameCut F J u hu) ?_
    (reports F J) (reports_tiny F J u hu) ?_
  · exact fun n => (repeatFrame_bij I _ (U_bij (depth n) (slots n))).1
  intro n x y hx hy e j i
  exact (F n i).shear_sub (hx j i) (hy j i) (congrFun (congrFun e j) i)

theorem fixed_frame_cuber :
    tupleMap J (cuber I u hu) '' hat (frameCut F J u hu) = hat (frameCut F J u hu) := by
  refine fixed_of_record (stageCube I u hu) (frameCut F J u hu) ?_
    (reports F J) (reports_tiny F J u hu) ?_
  · exact fun n => (repeatFrame_bij I _ (L_bij (depth n) (slots n))).1
  intro n x y hx hy e j i
  exact (F n i).cube_sub (hx j i) (hy j i) (congrFun (congrFun e j) i)

#print axioms reports_tiny
#print axioms fixed_frame_shear
#print axioms fixed_frame_cuber

end Graviterra.Shear
end

end ShearHatCuts

section ScalarFrames

/-!
# Graviterra — countably generated cuts and the frame maps

Use any countable family of cuts, allowing arbitrary depth dependence.
Adjoin every partial coordinate selection on the frame set, including
zero padding, repetition and all permutations. The resulting diagram
still admits the exchange.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarSyntax ScalarGenerated

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev Selector (I : Type) := I → Option I

def frameStage (e : Selector I) : Operators (model I u hu) :=
  fun _ => {
    toFun := fun v i => (e i).elim 0 v
    map_zero' := by funext i; cases e i <;> rfl
    map_add' := by intro v w; funext i
                   change (e i).elim 0 (v + w) = (e i).elim 0 v + (e i).elim 0 w
                   cases e i
                   · exact (add_zero _).symm
                   rfl }

def frame (e : Selector I) := liftEnd (model I u hu) (frameStage u hu e)

theorem frame_commute (e : Selector I) (T : (n : ℕ) → AddMonoid.End (Core n)) :
    ∀ x, frame u hu e (liftEnd (model I u hu) (fun n => repeatFrame I (T n)) x) =
      liftEnd (model I u hu) (fun n => repeatFrame I (T n)) (frame u hu e x) := by
  let A : Operators (model I u hu) := fun n => repeatFrame I (T n)
  have f : frameStage u hu e * A = A * frameStage u hu e := by
    funext n
    apply AddMonoidHom.ext
    intro x
    funext i
    change (e i).elim 0 (fun j => T n (x j)) = T n ((e i).elim 0 x)
    cases e i with
    | none => exact (map_zero (T n)).symm
    | some j => rfl
  intro x
  obtain ⟨v,rfl⟩ := onto (model I u hu) x
  change realize (model I u hu) (fun n w => frameStage u hu e n (A n (v n w))) =
    realize (model I u hu) (fun n w => A n (frameStage u hu e n (v n w)))
  apply congrArg (realize (model I u hu))
  funext n w
  exact DFunLike.congr_fun (congrFun f n) (v n w)

variable {A : Type} [Countable A] (cuts : A → Cuts I)

def sensors : ListOf (V I u hu) where
  index := A ⊕ Selector I
  small := by classical exact inferInstanceAs (Countable (A ⊕ (I → Option I)))
  sort := Sum.elim (fun _ => Unit) (fun _ => Bool)
  fin := by
    rintro (a|e)
    · exact inferInstanceAs (Fintype Unit)
    exact inferInstanceAs (Fintype Bool)
  pred := by
    rintro (a|e)
    · exact hat (frameCut (cuts a) Unit u hu)
    exact ScalarTerms.graph (frame u hu e)

variable [Module ℚ (V I u hu)]

theorem data : Source (ambient (model I u hu)) (sensors u hu cuts) where
  ranks := Hat.ranks _
  linear := Hat.linear _
  entries := by
    rintro (a|e)
    · exact ⟨frameCut (cuts a) Unit u hu,rfl⟩
    exact has_graph _ (frameStage u hu e)

def diagram := complete (data u hu cuts)

theorem has_cut (a : A) : (diagram u hu cuts).has (hat (frameCut (cuts a) Unit u hu)) :=
  entry (data u hu cuts) (.inl a)

theorem has_frame (e : Selector I) : (diagram u hu cuts).has (ScalarTerms.graph (frame u hu e)) :=
  entry (data u hu cuts) (.inr e)

theorem keep_repeat (T : (n : ℕ) → AddMonoid.End (Core n))
    (h : ∀ a, tupleMap Unit (liftEnd (model I u hu) (fun n => repeatFrame I (T n))) ''
      hat (frameCut (cuts a) Unit u hu) = hat (frameCut (cuts a) Unit u hu)) :
    Preserves (diagram u hu cuts)
      (liftEnd (model I u hu) (fun n => repeatFrame I (T n))) := by
  apply keeps (data u hu cuts) (has_graph _ _)
  rintro (a|e) v hv
  · exact (h a).subset ⟨v,hv,rfl⟩
  exact (frame_commute u hu e T (v false)).trans (congrArg _ hv)

theorem keep_shear : Preserves (diagram u hu cuts) (shear I u hu) :=
  keep_repeat u hu cuts (fun n => U (depth n) (slots n))
    (fun a => fixed_frame_shear (cuts a) Unit u hu)

theorem keep_cuber : Preserves (diagram u hu cuts) (cuber I u hu) :=
  keep_repeat u hu cuts (fun n => L (depth n) (slots n))
    (fun a => fixed_frame_cuber (cuts a) Unit u hu)

theorem countable_exchange :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      Conjugate ℚ (diagram u hu cuts) (shear I u hu) (action I u hu c) ∧
      Swap ℚ (diagram u hu cuts) (shear I u hu) (action I u hu c) :=
  exchange I u hu _ (incl _) (dense _) (ScalarGenerated.lin _)
    (keep_shear u hu cuts) (keep_cuber u hu cuts)

#print axioms frame_commute
#print axioms has_cut
#print axioms has_frame
#print axioms countable_exchange

end Graviterra.Gaussian
end

end ScalarFrames
