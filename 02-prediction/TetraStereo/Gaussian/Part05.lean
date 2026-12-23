module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TetraStereo.Gaussian.Part03

@[expose] public section

section ShearPairs

/-!
# Graviterra — a two-coordinate recursion for integral tensor shears

We count the kernels of powers of the shift by an arbitrary integer scalar.
The first estimate needs only triangularity. For the second, the two coordinates
are coupled and the kernel is controlled by the adjacent powers. All maps act on
actual finite additive groups and the cardinalities are ordinary natural numbers.
-/

noncomputable section
namespace Graviterra.Shear
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Size of the actual kernel, with all torsion retained. -/
def null (A : AddMonoid.End V) : ℕ := Nat.card A.ker

theorem null_pos [Finite V] (A : AddMonoid.End V) : 0 < null A :=
  Nat.card_pos

theorem null_le [Finite V] (A : AddMonoid.End V) : null A ≤ Nat.card V :=
  Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ A.ker))

theorem null_inj (A : AddMonoid.End V) (h : Function.Injective A) : null A = 1 := by
  have : Subsingleton A.ker := ⟨fun x y => Subtype.ext (h
    ((AddMonoidHom.mem_ker.mp x.property).trans (AddMonoidHom.mem_ker.mp y.property).symm))⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

@[simp] theorem null_id : null (1 : AddMonoid.End V) = 1 :=
  null_inj _ (fun _ _ h => h)

/-- On a fibre of the first readout, the second readout is determined modulo
the kernel of B. Choose an origin in each nonempty fibre to inject the whole
family into the product of the first readouts and that kernel. -/
theorem count {α β : Type*} [Finite β] [Finite V] (p : α → β) (x : α → V) (B : AddMonoid.End V)
    (inj : ∀ i j, p i = p j → x i = x j → i = j)
    (same : ∀ i j, p i = p j → B (x i) = B (x j)) :
    Nat.card α ≤ Nat.card β * null B := by
  classical
  let q : β → V := fun b => if h : ∃ i, p i = b then x h.choose else 0
  have hq (i : α) : x i - q (p i) ∈ B.ker := by
    have h : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [q, dite_eq_left h]
    erw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact same _ _ h.choose_spec.symm
  let f : α → β × B.ker := fun i => (p i, ⟨_, hq i⟩)
  have hf : Function.Injective f := by
    intro i j hij
    have hp : p i = p j := congrArg Prod.fst hij
    have hx : x i - q (p i) = x j - q (p j) := congrArg (fun b => b.2.val) hij
    rw [hp] at hx
    exact inj _ _ hp (sub_left_inj.mp hx)
  simpa only [Nat.card_prod, null] using Nat.card_le_card_of_injective f hf

theorem null_mul_le [Finite V] (A B : AddMonoid.End V) :
    null (A * B) ≤ null A * null B := by
  let p : (A * B).ker → A.ker := fun i => ⟨B i, i.property⟩
  exact count p Subtype.val B (fun _ _ _ => Subtype.ext) (fun _ _ h => congrArg Subtype.val h)

theorem null_pow_le [Finite V] (A : AddMonoid.End V) (k : ℕ) :
    null (A ^ k) ≤ null A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (null_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

/-- The direct sum of two endomorphisms, in product coordinates. -/
def diag (A : AddMonoid.End V) (B : AddMonoid.End W) : AddMonoid.End (V × W) where
  toFun z := (A z.1, B z.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

@[simp] theorem diag_apply (A : AddMonoid.End V) (B : AddMonoid.End W) (z : V × W) :
    diag A B z = (A z.1, B z.2) := rfl

theorem null_diag (A : AddMonoid.End V) (B : AddMonoid.End W) :
    null (diag A B) = null A * null B := by
  let e : (diag A B).ker ≃ A.ker × B.ker :=
    { toFun := fun z => (⟨z.val.1, congrArg Prod.fst (AddMonoidHom.mem_ker.mp z.property)⟩,
                         ⟨z.val.2, congrArg Prod.snd (AddMonoidHom.mem_ker.mp z.property)⟩)
      invFun := fun z => ⟨(z.1, z.2), Prod.ext (AddMonoidHom.mem_ker.mp z.1.property)
        (AddMonoidHom.mem_ker.mp z.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [null, Nat.card_congr e, Nat.card_prod]
  rfl

theorem diag_pow (A : AddMonoid.End V) (B : AddMonoid.End W) (k : ℕ) :
    (diag A B)^k = diag (A^k) (B^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; rfl

/-- Lower triangular block with repeated diagonal. -/
def pair (A C : AddMonoid.End V) : AddMonoid.End (V × V) where
  toFun z := (A z.1, A z.2 + C z.1)
  map_zero' := by simp
  map_add' u v := by simp [add_add_add_comm]

@[simp] theorem pair_apply (A C : AddMonoid.End V) (z : V × V) :
    pair A C z = (A z.1, A z.2 + C z.1) := rfl

theorem null_pair_le [Finite V] (A C : AddMonoid.End V) :
    null (pair A C) ≤ null A ^ 2 := by
  rw [sq]
  let p : (pair A C).ker → A.ker :=
    fun i => ⟨i.val.1, congrArg Prod.fst (AddMonoidHom.mem_ker.mp i.property)⟩
  refine count p (fun i => i.val.2) A ?_ ?_
  · intro i j hp h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hp) h)
  intro i j hp
  have e : i.val.1 = j.val.1 := congrArg Subtype.val hp
  have eq (i : (pair A C).ker) : A i.val.2 + C i.val.1 = 0 :=
    congrArg Prod.snd (AddMonoidHom.mem_ker.mp i.property)
  exact add_right_cancel (show A i.val.2 + C j.val.1 = A j.val.2 + C j.val.1 by
    rw [← e, eq, e, eq])

/-- An explicit adjacent-power formula for a coupled block, valid in all
characteristics. -/
theorem pair_pow (A C : AddMonoid.End V) (comm : ∀ x, A (C x) = C (A x)) (k : ℕ) :
    (pair A C)^(k+1) = pair (A^(k+1)) ((k+1) • (C * A^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' _ (k + 1), ih, pow_succ' A (k + 1)]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change A ((A^(k+1)) z.2 + (k+1) • C ((A^k) z.1)) + C ((A^(k+1)) z.1) =
      A ((A^(k+1)) z.2) + (k + 1 + 1) • C ((A^(k+1)) z.1)
    rw [map_add, map_nsmul, comm, add_assoc, succ_nsmul _ (k + 1)]
    rw [pow_succ' A k]
    rfl

/-- The y-coordinate of a vector in the kernel lies in the next power
kernel. Fixing y determines the preceding-power image of x modulo ker(c).
Here c can be multiplication by any scalar composed with a commuting
automorphism. -/
theorem adjacent [Finite V] (A c : AddMonoid.End V)
    (comm : ∀ x, A (c x) = c (A x)) (k : ℕ) :
    null (pair (A^(k+1)) (c * A^k)) ≤
      null (A^(k+2)) * (null c * null (A^k)) := by
  let F := pair (A^(k+1)) (c * A^k)
  have left (z : F.ker) : (A^(k+1)) z.val.1 = 0 :=
    congrArg Prod.fst (AddMonoidHom.mem_ker.mp z.property)
  have right (z : F.ker) : (A^(k+1)) z.val.2 + c ((A^k) z.val.1) = 0 :=
    congrArg Prod.snd (AddMonoidHom.mem_ker.mp z.property)
  have van (z : F.ker) : (A^(k+2)) z.val.2 = 0 := by
    have h := congrArg A (right z)
    rw [map_add, comm, map_zero] at h
    rw [pow_succ' A (k+1)]
    have h0 : A ((A^k) z.val.1) = 0 := by
      change (A * A^k) _ = _
      rw [← pow_succ']
      exact left z
    rwa [h0, map_zero, add_zero] at h
  let p : F.ker → (A^(k+2)).ker := fun z => ⟨z.val.2, van z⟩
  refine le_trans (count p (fun z => z.val.1) (c * A^k) ?_ ?_)
    (Nat.mul_le_mul_left _ (null_mul_le c _))
  · intro i j hp h
    exact Subtype.ext (Prod.ext h (congrArg Subtype.val hp))
  intro i j hp
  have e : i.val.2 = j.val.2 := congrArg Subtype.val hp
  apply add_left_cancel (a := (A^(k+1)) i.val.2)
  exact (right i).trans ((e ▸ right j).symm)

/-- The shear of the two-dimensional plane on tensoring with A. -/
def plane (A : AddMonoid.End V) := pair A (2 • A)

theorem plane_shift_pow (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    (plane A - (a : AddMonoid.End (V × V)))^(k+1) =
      pair ((A - (a : AddMonoid.End V))^(k+1)) (((↑((k+1) * 2) : AddMonoid.End V) * A) * (A - (a : AddMonoid.End V))^k) := by
  have h : plane A - (a : AddMonoid.End (V × V)) = pair (A - (a : AddMonoid.End V)) (2 • A) := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change A z.2 + 2 • A z.1 - a • z.2 = A z.2 - a • z.2 + 2 • A z.1
    rw [sub_add_eq_add_sub]
  have c (x : V) : (A - (a : AddMonoid.End V) : AddMonoid.End V) ((2 • A) x) = (2 • A) ((A - (a : AddMonoid.End V)) x) := by
    change A (2 • A x) - a • (2 • A x) = 2 • A (A x - a • x)
    rw [map_nsmul, map_sub, map_zsmul, smul_sub, smul_comm (2 : ℕ) a]
  rw [h, pair_pow _ _ c]
  congr 1
  refine AddMonoidHom.ext fun x => ?_
  change (k+1) • (2 • A (((A - (a : AddMonoid.End V))^k) x)) = ((k+1) * 2) • A (((A - (a : AddMonoid.End V))^k) x)
  rw [mul_smul]

theorem plane_adjacent [Finite V] (A : AddMonoid.End V) (hA : Function.Injective A)
    (a : ℤ) (k : ℕ) :
    null ((plane A - (a : AddMonoid.End (V × V)))^(k+1)) ≤
      null ((A - (a : AddMonoid.End V))^(k+2)) * (null (↑((k+1) * 2) : AddMonoid.End V) * null ((A - (a : AddMonoid.End V))^k)) := by
  rw [plane_shift_pow]
  set m := (k+1)*2
  have h (x : V) : (A - (a : AddMonoid.End V) : AddMonoid.End V) (((m : AddMonoid.End V) * A) x) =
      ((m : AddMonoid.End V) * A) ((A - (a : AddMonoid.End V)) x) := by
    change A (m • A x) - a • (m • A x) = m • A (A x - a • x)
    rw [map_nsmul, map_sub, map_zsmul, smul_sub, smul_comm m a]
  refine (adjacent _ _ h k).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  simpa only [null_inj A hA, mul_one] using null_mul_le (m : AddMonoid.End V) A

theorem plane_mono [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    null ((plane A - (a : AddMonoid.End (V × V)))^k) ≤ null ((A - (a : AddMonoid.End V))^k)^2 := by
  cases k with
  | zero => simp
  | succ k => rw [plane_shift_pow]; exact null_pair_le _ _

#print axioms null_mul_le
#print axioms adjacent
#print axioms plane_adjacent
#print axioms plane_mono

end Graviterra.Shear
end

end ShearPairs

section ShearStage

/-!
# Graviterra — the finite exterior shear in coordinates

Order the eight monomials as
  ((1, v∧f), (v, f)), ((r, v∧f∧r), (v∧r, f∧r)).
The first pair in each half is fixed. The second carries the shear v ↦ v + 2 f.
Each additional tensor slot is therefore two copies of the same four-block map.
The stage is built from the actual cyclic group ℤ/(2^N), without a hypothesis on
the ranks or elementary divisors.
-/

noncomputable section
namespace Graviterra.Shear

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem diag_inj {A : AddMonoid.End V} {B : AddMonoid.End W}
    (hA : Function.Injective A) (hB : Function.Injective B) :
    Function.Injective (diag A B) :=
  fun _ _ h => Prod.ext (hA (congrArg Prod.fst h)) (hB (congrArg Prod.snd h))

theorem pair_inj {A C : AddMonoid.End V} (hA : Function.Injective A) :
    Function.Injective (pair A C) := by
  intro i j e
  have h : i.1 = j.1 := hA (congrArg Prod.fst e)
  have t : A i.2 + C i.1 = A j.2 + C j.1 := congrArg Prod.snd e
  rw [h] at t
  exact Prod.ext h (hA (add_right_cancel t))

abbrev Half (V : Type*) := (V × V) × (V × V)
abbrev Oct (V : Type*) := Half V × Half V

def half (A : AddMonoid.End V) : AddMonoid.End (Half V) :=
  diag (diag A A) (plane A)

def slot (A : AddMonoid.End V) : AddMonoid.End (Oct V) :=
  diag (half A) (half A)

theorem slot_inj {A : AddMonoid.End V} (hA : Function.Injective A) :
    Function.Injective (slot A) := by
  have hh : Function.Injective (half A) := diag_inj (diag_inj hA hA) (pair_inj hA)
  exact diag_inj hh hh

/-- Count the kernel of the shifted power after adding one tensor slot. -/
def K (A : AddMonoid.End V) (a : ℤ) (k : ℕ) : ℕ :=
  null ((A - (a : AddMonoid.End V)) ^ k)

theorem K_diag (A : AddMonoid.End V) (B : AddMonoid.End W) (a : ℤ) (k : ℕ) :
    K (diag A B) a k = K A a k * K B a k := by
  have h : diag A B - (a : AddMonoid.End (V × W)) =
      diag (A - (a : AddMonoid.End V)) (B - (a : AddMonoid.End W)) := rfl
  unfold K
  rw [h, diag_pow, null_diag]

theorem K_slot (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    K (slot A) a k = (K A a k)^4 * (K (plane A) a k)^2 := by
  simp only [slot, half, K_diag]
  ring

theorem K_slot_mono [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    K (slot A) a k ≤ (K A a k)^8 := by
  rw [K_slot]
  calc
    _ ≤ (K A a k)^4 * ((K A a k)^2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (plane_mono A a k) 2)
    _ = _ := by ring

/-- A bundled finite additive group with endomorphism lets the tensor dimension
change at each recursion. -/
structure Block where
  Space : Type
  [additive : AddCommGroup Space]
  [finite : Finite Space]
  act : AddMonoid.End Space

attribute [instance] Block.additive Block.finite

def start (N : ℕ) : Block where
  Space := ZMod (2^N)
  act := 1

def extend (S : Block) : Block where
  Space := Oct S.Space
  act := slot S.act

def tensor (N : ℕ) : ℕ → Block
  | 0 => start N
  | m+1 => extend (tensor N m)

/-- One frame component at arbitrary depth and slot count. -/
abbrev Stage (N m : ℕ) := (tensor N m).Space

/-- Concrete tensor power of the exterior shear. -/
def U (N m : ℕ) : AddMonoid.End (Stage N m) := (tensor N m).act

theorem U_inj (N m : ℕ) : Function.Injective (U N m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact slot_inj ih

theorem U_bij (N m : ℕ) : Function.Bijective (U N m) :=
  ⟨U_inj N m, Finite.surjective_of_injective (U_inj N m)⟩

theorem card_oct (V : Type*) : Nat.card (Oct V) = Nat.card V ^ 8 := by
  simp only [Oct, Half, Nat.card_prod]
  ring

theorem card_stage (N m : ℕ) : Nat.card (Stage N m) = 2 ^ (N * 8^m) := by
  induction m with
  | zero =>
    change Nat.card (ZMod (2^N)) = _
    rw [Nat.card_eq_fintype_card, ZMod.card, pow_zero, mul_one]
  | succ m ih =>
    change Nat.card (Oct (Stage N m)) = _
    rw [card_oct, ih, ← pow_mul, pow_succ 8 m, mul_assoc]

theorem null_nsmul_prod (k : ℕ) :
    null (k : AddMonoid.End (V × W)) =
      null (k : AddMonoid.End V) * null (k : AddMonoid.End W) :=
  null_diag (k : AddMonoid.End V) (k : AddMonoid.End W)

theorem null_nsmul_oct (k : ℕ) :
    null (k : AddMonoid.End (Oct V)) = null (k : AddMonoid.End V)^8 := by
  simp only [Oct, Half, null_nsmul_prod]
  ring

theorem cyclic_torsion [Finite V] [IsAddCyclic V] {k : ℕ} (hk : 0 < k) :
    null (k : AddMonoid.End V) ≤ k := by
  classical
  let _ := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter fun x => k • x = 0
  have h : s.card ≤ k := IsAddCyclic.card_nsmul_eq_zero_le hk
  let f : (k : AddMonoid.End V).ker → s :=
    fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
  refine le_trans (Nat.card_le_card_of_injective f ?_) ?_
  · exact fun _ _ e => Subtype.ext (congrArg (fun z : s => z.val) e)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

theorem stage_torsion (N m : ℕ) {k : ℕ} (hk : 0 < k) :
    null (k : AddMonoid.End (Stage N m)) ≤ k ^ (8 ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_one]
    exact cyclic_torsion (V := ZMod (2 ^ N)) hk
  | succ m ih =>
    change null (k : AddMonoid.End (Oct (Stage N m))) ≤ _
    rw [null_nsmul_oct, pow_succ 8 m, pow_mul]
    exact Nat.pow_le_pow_left ih 8

theorem U_recurrence (N m : ℕ) (a : ℤ) (k : ℕ) :
    K (U N (m+1)) a (k+1) ≤
      K (U N m) a (k+1)^4 *
        (K (U N m) a (k+2) * (((k+1) * 2)^(8^m) * K (U N m) a k))^2 := by
  change K (slot (U N m)) _ _ ≤ _
  rw [K_slot]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  refine (plane_adjacent _ (U_inj N m) a k).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (stage_torsion N m (by positivity)))

#print axioms K_slot_mono
#print axioms U_bij
#print axioms card_stage
#print axioms stage_torsion
#print axioms U_recurrence

end Graviterra.Shear
end

end ShearStage

section ShearHeat

/-!
# Graviterra — quantitative decay from the adjacent-power recursion

Here q(m,k) denotes the logarithm of the k-th power kernel per coordinate
after m slots. It decreases with m. Sum the recursion over the slots, then
twice in the power index. This avoids any diagonal-form assumption.
-/

noncomputable section
namespace Graviterra.Shear

structure Heat (B : ℝ) (q : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ m k, 0 ≤ q m k
  bound : ∀ m k, q m k ≤ B
  start : ∀ m, q m 0 = 0
  mono : ∀ m k, q (m+1) k ≤ q m k
  step : ∀ m k, 4 * q (m+1) (k+1) ≤
    2 * q m (k+1) + q m (k+2) + q m k + 2 * ((k : ℝ) + 1)

namespace Heat
variable {q : ℕ → ℕ → ℝ} {B : ℝ} (H : Heat B q)

def mass (q : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ := ∑ i ∈ Finset.range m, q i k

lemma mass_step (m k : ℕ) : mass q (m+1) k = mass q m k + q m k :=
  Finset.sum_range_succ _ _

include H

lemma mass_le (m k : ℕ) : mass q m k ≤ m * B := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [mass_step, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (H.bound m k)

lemma mass_ge (m k : ℕ) : m * q m k ≤ mass q m k := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_left (H.mono m k) (Nat.cast_nonneg (α := ℝ) m)
    rw [mass_step, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (h.trans ih) (H.mono m k)

lemma telescope (m k : ℕ) :
    2 * mass q m (k+1) + 4 * q m (k+1) ≤
      mass q m (k+2) + mass q m k + 4 * q 0 (k+1) + 2 * m * ((k : ℝ) + 1) := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    simp only [mass_step, Nat.cast_succ]
    linarith only [ih, H.step m k]

lemma slope (m k : ℕ) :
    mass q m 1 ≤ mass q m (k+1) - mass q m k + 4 * k * B + m * k * ((k : ℝ)+1) := by
  induction k with
  | zero => simp [mass, H.start]
  | succ k ih =>
    simp only [Nat.cast_succ]
    linarith only [ih, H.telescope m k, H.nonneg m (k+1), H.bound 0 (k+1)]

lemma integrate (m t : ℕ) :
    t * mass q m 1 ≤ mass q m t + 2 * t * ((t : ℝ)-1) * B +
      (m : ℝ) * (t-1 : ℝ) * t * ((t : ℝ)+1) / 3 := by
  induction t with
  | zero => simp [mass, H.start]
  | succ t ih =>
    simp only [Nat.cast_succ]
    linarith only [ih, H.slope m t]

/-- The auxiliary integer t may be fixed independently of both slot count
and depth. This suffices to force normalized nullity to vanish jointly. -/
theorem estimate {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hB : 0 < B) :
    q m 1 / B ≤ 1 / (t : ℝ) + 2 * ((t : ℝ)-1) / m + ((t : ℝ)^2 - 1) / (3*B) := by
  have mt : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have mm : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := mul_le_mul_of_nonneg_left (H.mass_ge m 1) mt.le
  field_simp
  linarith only [h, H.integrate m t, H.mass_le m t]

#print axioms slope
#print axioms estimate

end Heat
end Graviterra.Shear
end

end ShearHeat

section ShearDecay

/-!
# Graviterra — vanishing scalar agreement, uniformly over varying shifts

Every stage has the original cardinal normalization. The number of tensor
slots and the modulus depth may tend to infinity in any relative order.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Topology

variable {V : Type*} [AddCommGroup V]

/-- Normalized kernel length, the deficit of normalized image length. -/
def defect (A : AddMonoid.End V) : ℝ :=
  Real.log (Nat.card A.ker) / Real.log (Nat.card V)

theorem defect_nonneg (A : AddMonoid.End V) : 0 ≤ defect A :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem log_card_stage (N m : ℕ) :
    Real.log (Nat.card (Stage N m)) = (8:ℝ)^m * (N * Real.log 2) := by
  rw [card_stage, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow]
  norm_num
  ring

/-- Unnormalized bits per coordinate, in natural logarithmic units. -/
def q (N : ℕ) (a : ℤ) (m k : ℕ) : ℝ :=
  Real.log (K (U N m) a k) / 8^m

lemma K_pos [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) : 0 < K A a k :=
  null_pos _

lemma logK_le [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) {u : ℕ}
    (h : K A a k ≤ u) : Real.log (K A a k) ≤ Real.log u :=
  Real.log_le_log (Nat.cast_pos.mpr (K_pos _ _ _)) (Nat.cast_le.mpr h)

theorem q_heat (N : ℕ) (a : ℤ) : Heat (N * Real.log 2) (q N a) where
  nonneg m k := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  bound m k := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 8^m)).mpr
    rw [mul_comm, ← log_card_stage]
    exact logK_le _ _ _ (null_le _)
  start m := by simp [q, K]
  mono m k := by
    have h : K (U N (m+1)) a k ≤ K (U N m) a k ^ 8 := K_slot_mono (U N m) a k
    have le := logK_le _ _ _ h
    rw [Nat.cast_pow, Real.log_pow] at le
    unfold q
    rw [pow_succ (8:ℝ)]
    field_simp
    norm_num at le
    linarith only [le]
  step m k := by
    have le := logK_le _ _ _ (U_recurrence N m a k)
    have hp (j : ℕ) : (0:ℝ) < K (U N m) a j := Nat.cast_pos.mpr (K_pos _ _ _)
    have hp₀ := hp k
    have hp₁ := hp (k + 1)
    have hp₂ := hp (k + 2)
    push_cast at le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at le
    push_cast at le
    have c := Real.log_le_self (by positivity : (0:ℝ) ≤ ((k:ℝ)+1) * 2)
    have e := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 8^m)
    unfold q
    rw [pow_succ (8:ℝ)]
    field_simp
    linarith only [le, e]

/-- A simultaneous finite bound for every integer scalar at this stage.
Every scalar of ℤ/(2^N) has such a representative. -/
theorem uniform_shift {N m t : ℕ} (hN : 0 < N) (hm : 0 < m) (ht : 0 < t) (a : ℤ) :
    defect (U N m - (a : AddMonoid.End (Stage N m))) ≤
      1 / (t : ℝ) + 2 * ((t : ℝ)-1) / m + ((t : ℝ)^2 - 1) / (3 * (N * Real.log 2)) := by
  have hB : 0 < (N : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos one_lt_two)
  have h := (q_heat N a).estimate hm ht hB
  rw [q, K, pow_one, null, div_div] at h
  unfold defect
  rw [log_card_stage]
  exact h

/-- The auxiliary shift a may depend on the stage. The result is valid for all
filters along which both scales diverge and therefore for all free ultrafilters
on the canonical sequence with m(N)=2N^4. -/
theorem shift_tendsto {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop) (a : ι → ℤ) :
    Tendsto (fun i => defect (U (N i) (m i) - (a i : AddMonoid.End (Stage (N i) (m i)))))
      l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i =>
    hb.trans_le (defect_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε)
  have ht' : 0 < t := Nat.cast_pos.mp ((one_div_pos.mpr hε).trans ht)
  have he : 1 / (t : ℝ) < ε :=
    (div_lt_iff₀ (Nat.cast_pos.mpr ht')).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp ht)
  have limm : Tendsto (fun i => (m i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have limN : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have lim : Tendsto (fun i =>
      1 / (t : ℝ) + 2 * ((t : ℝ)-1) / m i +
        ((t : ℝ)^2 - 1) / (3 * (N i * Real.log 2))) l (𝓝 (1 / (t : ℝ))) := by
    have den := (limN.atTop_mul_const (Real.log_pos one_lt_two)).const_mul_atTop
      (by norm_num : (0:ℝ) < 3)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := 1 / (t : ℝ))).add
        ((tendsto_const_nhds (x := 2 * ((t : ℝ)-1))).div_atTop limm) |>.add
          ((tendsto_const_nhds (x := (t : ℝ)^2 - 1)).div_atTop den)
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hm.eventually (eventually_gt_atTop 0),
    lim.eventually (gt_mem_nhds he)] with i hi hj h
  exact lt_of_le_of_lt (uniform_shift hi hj ht' (a i)) h

#print axioms q_heat
#print axioms uniform_shift
#print axioms shift_tendsto

end Graviterra.Shear
end

end ShearDecay

section ShearPolynomial

/-!
# Graviterra — every fixed nonzero polynomial in the shear has full limiting rank

Factor P at 1. The power of X − 1 costs at most its multiplicity times the
one-step defect. For a remaining factor Q with Q(1) nonzero, triangularity
costs at most log |Q(1)| per coordinate. Both deficits vanish after normalization.
-/

noncomputable section
namespace Graviterra.Shear
open Polynomial Filter Topology

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem eval_diag (A : AddMonoid.End V) (B : AddMonoid.End W) (p : ℤ[X]) :
    aeval (diag A B) p = diag (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; rfl
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, map_mul _ _ X, ih, aeval_X, aeval_X, aeval_X]
    rfl

theorem eval_pair (A D : AddMonoid.End V) (p : ℤ[X]) :
    ∃ E, aeval (pair A D) p = pair (aeval A p) E := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [aeval_C, aeval_C]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    exact (add_zero _).symm
  | add p q hp hq =>
    obtain ⟨C, hC⟩ := hp
    obtain ⟨D, hD⟩ := hq
    refine ⟨C + D, ?_⟩
    rw [map_add, map_add, hC, hD]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    exact add_add_add_comm _ _ _ _
  | monomial k c ih =>
    obtain ⟨E, hE⟩ := ih
    let B := aeval A (C c * X^k)
    refine ⟨B * D + E * A, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, hE, aeval_X, aeval_X]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change B (A z.2 + D z.1) + E (A z.1) = B (A z.2) + (B (D z.1) + E (A z.1))
    rw [map_add, add_assoc]

theorem eval_slot_le [Finite V] (A : AddMonoid.End V) (p : ℤ[X]) :
    null (aeval (slot A) p) ≤ null (aeval A p)^8 := by
  obtain ⟨E, h⟩ := eval_pair A (2 • A) p
  simp only [slot, half, plane, eval_diag, null_diag, h]
  have hq := Nat.mul_le_mul_left (null (aeval A p) * null (aeval A p)) (null_pair_le (aeval A p) E)
  refine (Nat.mul_le_mul hq hq).trans_eq ?_
  ring

theorem integer_torsion [Finite V] [IsAddCyclic V] {a : ℤ} (ha : a ≠ 0) :
    null (a : AddMonoid.End V) ≤ a.natAbs := by
  have h := cyclic_torsion (V := V) (Int.natAbs_pos.mpr ha)
  let f : (a : AddMonoid.End V).ker → (a.natAbs : AddMonoid.End V).ker := fun z =>
    ⟨z, by
      change a.natAbs • z.val = 0
      rw [← natCast_zsmul]
      have h0 : a • z.val = 0 := z.property
      rcases Int.natAbs_eq a with h | h
      · rw [← h]; exact h0
      · have h1 : -(a.natAbs : ℤ) • z.val = 0 :=
          (congrArg (fun n : ℤ => n • z.val) h.symm).trans h0
        rwa [neg_smul, neg_eq_zero] at h1⟩
  exact (Nat.card_le_card_of_injective f fun _ _ e =>
    Subtype.ext (congrArg (fun z : (a.natAbs : AddMonoid.End V).ker => z.val) e)).trans h

theorem triangular_bound (N m : ℕ) {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    null (aeval (U N m) p) ≤ (p.eval 1).natAbs ^ (8^m) := by
  induction m with
  | zero =>
    change null (aeval (1 : AddMonoid.End (ZMod (2^N))) p) ≤ _
    have h := aeval_algebraMap_apply_eq_algebraMap_eval
      (A := AddMonoid.End (ZMod (2^N))) (1 : ℤ) p
    rw [map_one] at h
    rw [h, pow_zero, pow_one]
    exact integer_torsion hp
  | succ m ih =>
    rw [pow_succ 8 m, pow_mul]
    exact (eval_slot_le (U N m) p).trans (Nat.pow_le_pow_left ih 8)

/-- The finite estimate keeps the multiplicity at 1 and the exact integer
whose logarithm controls the residual loss. -/
theorem polynomial_count (N m j : ℕ) {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    null (aeval (U N m) ((X - 1)^j * p)) ≤
      null (U N m - 1)^j * (p.eval 1).natAbs^(8^m) := by
  rw [map_mul, map_pow, map_sub, aeval_X, map_one]
  exact (null_mul_le _ _).trans (Nat.mul_le_mul (null_pow_le _ _) (triangular_bound N m hp))

theorem polynomial_estimate (N m j : ℕ) {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    defect (aeval (U N m) ((X - 1)^j * p)) ≤
      j * defect (U N m - 1) + Real.log (p.eval 1).natAbs / (N * Real.log 2) := by
  have hpos := null_pos (U N m - 1)
  have hp' := Int.natAbs_pos.mpr hp
  have h := Real.log_le_log (Nat.cast_pos.mpr (null_pos _))
    (Nat.cast_le.mpr (polynomial_count N m j hp) : (_ : ℝ) ≤ _)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_pow, Nat.cast_ofNat] at h
  unfold defect
  apply (div_le_div_of_nonneg_right h (Real.log_natCast_nonneg _)).trans_eq
  rw [add_div, mul_div_assoc, log_card_stage, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- No relative growth condition on the modulus depth and the slot count. -/
theorem polynomial_tendsto {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop) {p : ℤ[X]} (hp : p ≠ 0) :
    Tendsto (fun i => defect (aeval (U (N i) (m i)) p)) l (𝓝 0) := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  rw [C_1] at he
  have hq' : q.eval 1 ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  let j := p.rootMultiplicity 1
  have h₁ : Tendsto (fun i => defect (U (N i) (m i) - 1)) l (𝓝 0) := by
    simpa only [Int.cast_one] using shift_tendsto hN hm (fun _ => 1)
  have limN : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₂ : Tendsto (fun i => Real.log (q.eval 1).natAbs / (N i * Real.log 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (limN.atTop_mul_const (Real.log_pos one_lt_two))
  have bound (i : ι) : defect (aeval (U (N i) (m i)) p) ≤
      j * defect (U (N i) (m i) - 1) + Real.log (q.eval 1).natAbs / (N i * Real.log 2) := by
    rw [he]
    exact polynomial_estimate (N i) (m i) j hq'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using (h₁.const_mul (j : ℝ)).add h₂)
    (fun _ => defect_nonneg _) bound

#print axioms eval_slot_le
#print axioms triangular_bound
#print axioms polynomial_count
#print axioms polynomial_estimate
#print axioms polynomial_tendsto

end Graviterra.Shear
end

end ShearPolynomial

section ShearCube

/-!
# Graviterra — inverse, reflection and cubing in the exact exterior tensor model

The slot maps v ↦ v + b f and f ↦ a f generate the affine semidirect product.
Their tensor action is calculated before taking limits. In particular scaling f
by 3 is an actual automorphism at every depth.
-/

noncomputable section
namespace Graviterra.Shear

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def step (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (V × V) where
  toFun z := (A z.1, a • A z.2 + b • A z.1)
  map_zero' := by simp
  map_add' u v := by simp [smul_add, add_add_add_comm]

theorem step_mul (A B : AddMonoid.End V) (a b c d : ℤ) :
    step A a b * step B c d = step (A * B) (a*c) (b + a*d) := by
  refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
  change a • A (c • B z.2 + d • B z.1) + b • A (B z.1) =
    (a*c) • A (B z.2) + (b+a*d) • A (B z.1)
  rw [map_add, map_zsmul, map_zsmul, smul_add, add_smul, mul_smul, mul_smul]
  rw [add_assoc, add_comm (b • _)]

theorem step_inj {A : AddMonoid.End V} {a : ℤ} (hA : Function.Injective A)
    (ha : Function.Injective (fun x : V => a • x)) (b : ℤ) :
    Function.Injective (step A a b) := by
  intro x y h
  have h1 : x.1 = y.1 := hA (congrArg Prod.fst h)
  have h2 : a • A x.2 + b • A x.1 = a • A y.2 + b • A y.1 := congrArg Prod.snd h
  rw [h1] at h2
  exact Prod.ext h1 (hA (ha (add_right_cancel h2)))

def affineHalf (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (Half V) :=
  diag (step A a 0) (step A a b)

def affineSlot (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (Oct V) :=
  diag (affineHalf A a b) (affineHalf A a b)

theorem diag_mul (A C : AddMonoid.End V) (B D : AddMonoid.End W) :
    diag A B * diag C D = diag (A * C) (B * D) := rfl

theorem affineSlot_mul (A B : AddMonoid.End V) (a b c d : ℤ) :
    affineSlot A a b * affineSlot B c d = affineSlot (A * B) (a*c) (b+a*d) := by
  simp only [affineSlot, affineHalf, diag_mul, step_mul, mul_zero, add_zero]

theorem affineSlot_inj {A : AddMonoid.End V} {a : ℤ} (hA : Function.Injective A)
    (ha : Function.Injective (fun x : V => a • x)) (b : ℤ) :
    Function.Injective (affineSlot A a b) := by
  have h := diag_inj (step_inj hA ha 0) (step_inj hA ha b)
  exact diag_inj h h

theorem affineSlot_one : affineSlot (1 : AddMonoid.End V) 1 0 = 1 := by
  have h : step (1 : AddMonoid.End V) 1 0 = 1 := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change (1:ℤ) • z.2 + (0:ℤ) • z.1 = z.2
    rw [one_smul, zero_smul, add_zero]
  simp only [affineSlot, affineHalf, h]
  rfl

theorem affineSlot_shear (A : AddMonoid.End V) : affineSlot A 1 2 = slot A := by
  have h₀ : step A 1 0 = diag A A := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change (1:ℤ) • A z.2 + (0:ℤ) • A z.1 = A z.2
    rw [one_smul, zero_smul, add_zero]
  have h : step A 1 2 = plane A := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change (1:ℤ) • A z.2 + (2:ℤ) • A z.1 = A z.2 + (2:ℕ) • A z.1
    rw [one_smul, ← natCast_zsmul]
    norm_num
  simp only [affineSlot, affineHalf, h₀, h, slot, half]

/-- Tensor action on the same recursive coordinate groups as U. -/
def T (N : ℕ) (a b : ℤ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => affineSlot (T N a b m) a b

theorem T_mul (N m : ℕ) (a b c d : ℤ) :
    T N a b m * T N c d m = T N (a*c) (b+a*d) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change affineSlot (T N a b m) a b * affineSlot (T N c d m) c d = _
    rw [affineSlot_mul, ih]
    rfl

theorem T_one (N m : ℕ) : T N 1 0 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change affineSlot (T N 1 0 m) 1 0 = _
    rw [ih, affineSlot_one]
    rfl

theorem T_U (N m : ℕ) : T N 1 2 m = U N m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change affineSlot (T N 1 2 m) 1 2 = _
    rw [ih, affineSlot_shear]
    rfl

theorem T_power (N m k : ℕ) (b : ℤ) :
    (T N 1 b m)^k = T N 1 (k * b) m := by
  induction k with
  | zero => simp [T_one]
  | succ k ih => rw [pow_succ, ih, T_mul, one_mul, one_mul, Nat.cast_succ, add_mul, one_mul]

def L (N m : ℕ) := T N 3 0 m
def reflect (N m : ℕ) := T N (-1) 0 m
def reverse (N m : ℕ) := T N 1 (-2) m

theorem L_bij (N m : ℕ) : Function.Bijective (L N m) := by
  suffices inj : Function.Injective (L N m) from
    ⟨inj, Finite.surjective_of_injective inj⟩
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    have h3 : (Nat.card (Stage N m)).Coprime 3 := by
      rw [card_stage]
      exact Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
    have inj : Function.Injective (fun x : Stage N m => (3:ℤ) • x) :=
      by
        intro x y e
        apply h3.nsmul_right_bijective.1
        change (3:ℕ) • x = (3:ℕ) • y
        rw [← natCast_zsmul, ← natCast_zsmul y]
        norm_num
        exact e
    exact affineSlot_inj ih inj 0

theorem cube (N m : ℕ) : L N m * U N m = U N m ^ 3 * L N m := by
  rw [← T_U, T_power]
  unfold L
  rw [T_mul, T_mul]
  norm_num

theorem orbit (N m j : ℕ) :
    L N m * U N m ^ (3^j) = U N m ^ (3^(j+1)) * L N m := by
  have h (k : ℕ) : L N m * U N m ^ k = (U N m ^ 3)^k * L N m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ k, ← mul_assoc, ih, mul_assoc, cube, ← mul_assoc, ← pow_succ]
  rw [h, ← pow_mul, pow_succ' 3 j]

theorem reverse_left (N m : ℕ) : reverse N m * U N m = 1 := by
  unfold reverse
  rw [← T_U, T_mul]
  norm_num [T_one]

theorem reverse_right (N m : ℕ) : U N m * reverse N m = 1 := by
  unfold reverse
  rw [← T_U, T_mul]
  norm_num [T_one]

theorem reflect_involutive (N m : ℕ) : reflect N m * reflect N m = 1 := by
  unfold reflect
  rw [T_mul]
  norm_num [T_one]

theorem reflect_shear (N m : ℕ) :
    reflect N m * U N m = reverse N m * reflect N m := by
  unfold reflect reverse
  rw [← T_U, T_mul, T_mul]
  norm_num

#print axioms T_mul
#print axioms T_U
#print axioms L_bij
#print axioms cube
#print axioms orbit
#print axioms reverse_left
#print axioms reverse_right
#print axioms reflect_shear

end Graviterra.Shear
end

end ShearCube

section ShearFrames

/-!
# Graviterra — integral polynomial invertibility on the actual function space

Take the product of the exterior tensor modules over any nonempty finite
set of frames, including the original 168 copies. Use depth N = n+1 and
m = 2N⁴, so every stage has positive logarithmic size. No particular choice
of the free ultrafilter is needed.
-/

noncomputable section
namespace Graviterra.Shear
open Polynomial Filter Topology Hat

section
variable {V : Type} [AddCommGroup V] (I : Type)

/-- Apply the same endomorphism on each of the frame components. -/
def repeatFrame : AddMonoid.End V →+* AddMonoid.End (I → V) where
  toFun A := {
    toFun := fun x i => A (x i)
    map_zero' := funext fun _ => map_zero A
    map_add' := fun _ _ => funext fun _ => map_add A _ _ }
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem repeatFrame_apply (A : AddMonoid.End V) (x : I → V) (i : I) :
    repeatFrame I A x i = A (x i) := rfl

theorem repeatFrame_aeval (A : AddMonoid.End V) (p : ℤ[X]) :
    aeval (repeatFrame I A) p = repeatFrame I (aeval A p) :=
  aeval_algHom_apply (RingHom.toIntAlgHom (S := AddMonoid.End (I → V))
    (repeatFrame (V := V) I)) A p

theorem repeatFrame_bij (A : AddMonoid.End V) (h : Function.Bijective A) :
    Function.Bijective (repeatFrame I A) := by
  refine ⟨fun x y e => funext fun i => h.1 (congrFun e i), ?_⟩
  intro y
  exact ⟨fun i => (h.2 (y i)).choose, funext fun i => (h.2 (y i)).choose_spec⟩

theorem defect_repeatFrame [Finite I] [Nonempty I] (A : AddMonoid.End V) :
    defect (repeatFrame I A) = defect A := by
  let e : (repeatFrame I A).ker ≃ (I → A.ker) :=
    { toFun := fun x i => ⟨x.val i, congrFun (AddMonoidHom.mem_ker.mp x.property) i⟩
      invFun := fun y => ⟨fun i => (y i).val,
        funext fun i => AddMonoidHom.mem_ker.mp (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold defect
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, mul_div_mul_left _ _ (by exact_mod_cast (Nat.card_pos (α := I)).ne')]

end

abbrev depth (n : ℕ) := n + 1
def slots (n : ℕ) := 2 * (depth n)^4
abbrev Core (n : ℕ) := Stage (depth n) (slots n)
abbrev Alphabet (I : Type) (n : ℕ) := I → Core n

instance core_fintype (n : ℕ) : Fintype (Core n) := Fintype.ofFinite _
instance core_nontrivial (n : ℕ) : Nontrivial (Core n) := by
  apply Finite.one_lt_card_iff_nontrivial.mp
  rw [card_stage]
  exact one_lt_pow₀ (by decide) (by unfold depth; positivity)

theorem slots_diverge : Tendsto slots atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_add_atTop_nat 1)
  intro n
  have h := le_self_pow₀ (show (1:ℕ) ≤ n+1 from Nat.succ_pos n) (by decide : (4:ℕ) ≠ 0)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

/-- The original function-space system on an arbitrary finite nonempty frame set. -/
def gaussian : System where
  V := Alphabet I
  fin := fun _ => Fintype.ofFinite _
  nt := fun _ => inferInstance
  U := u
  cofinal := hu

abbrev Gaussian := Space (gaussian I u hu)

def stageShear : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (U (depth n) (slots n))

def stageCube : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (L (depth n) (slots n))

def shear := liftEnd (gaussian I u hu) (stageShear I u hu)
def cuber := liftEnd (gaussian I u hu) (stageCube I u hu)

theorem regular : Regular (gaussian I u hu) (stageShear I u hu) := by
  intro p hp
  have h := polynomial_tendsto (tendsto_add_atTop_nat 1) slots_diverge hp
  apply Tendsto.mono_left _ hu
  apply h.congr
  intro n
  change defect (aeval (U (depth n) (slots n)) p) =
    defect (aeval (repeatFrame I (U (depth n) (slots n))) p)
  rw [repeatFrame_aeval, defect_repeatFrame]

/-- Every nonzero integral polynomial is bijective, on the actual quotient. -/
theorem integral_bijective (p : ℤ[X]) (hp : p ≠ 0) :
    Function.Bijective (aeval (shear I u hu) p) :=
  regular_bijective _ _ (regular I u hu) p hp

theorem shear_bijective : Function.Bijective (shear I u hu) := by
  simpa only [aeval_X] using integral_bijective I u hu X X_ne_zero

theorem cuber_bijective : Function.Bijective (cuber I u hu) := by
  apply liftEnd_bijective
  apply tendsto_const_nhds.congr
  intro n
  change 0 = defect (repeatFrame I (L (depth n) (slots n)))
  rw [defect_repeatFrame]
  have h := null_inj _ (L_bij (depth n) (slots n)).1
  unfold null at h
  simp only [defect, h, Nat.cast_one, Real.log_one, zero_div]

private theorem repeat_cube {V : Type} [AddCommGroup V] (F : Type) (A B : AddMonoid.End V)
    (h : B * A = A^3 * B) :
    repeatFrame F B * repeatFrame F A = (repeatFrame F A)^3 * repeatFrame F B := by
  rw [← map_pow, ← map_mul, ← map_mul, h]

private theorem transport_cube {S : Hat.System} {A B : Operators S}
    (h : ∀ n, B n * A n = A n ^ 3 * B n) :
    liftEnd S B * liftEnd S A = (liftEnd S A)^3 * liftEnd S B := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Hat.onto S x
  change liftEnd S B (liftEnd S A (realize S f)) =
    liftEnd S A (liftEnd S A (liftEnd S A (liftEnd S B (realize S f))))
  simp only [liftEnd_apply]
  apply congrArg
  funext n w
  exact DFunLike.congr_fun (h n) (f n w)

/-- The cubing identity holds as an operator identity before and after
passage to the function quotient. -/
theorem cuber_shear :
    cuber I u hu * shear I u hu = (shear I u hu)^3 * cuber I u hu := by
  exact transport_cube (S := gaussian I u hu) (A := stageShear I u hu) (B := stageCube I u hu)
    fun n => repeat_cube I _ _ (cube (depth n) (slots n))

private theorem repeat_shift {V : Type} [AddCommGroup V] (F : Type) (A : AddMonoid.End V)
    (a : ℤ) : repeatFrame F A - (a : AddMonoid.End (F → V)) =
       repeatFrame F (A - (a : AddMonoid.End V)) := rfl

/-- Any sequence of scalar residues has full limiting separation.
This assertion is at the finite-stage rank level and permits dependence
on n of the scalar chosen to minimize the distance. -/
theorem full_separation (a : ℕ → ℤ) :
    Tendsto (fun n => defect (stageShear I u hu n -
      (a n : AddMonoid.End ((gaussian I u hu).V n)))) (along (gaussian I u hu)) (𝓝 0) := by
  have h := shift_tendsto (tendsto_add_atTop_nat 1) slots_diverge a
  apply Tendsto.mono_left _ hu
  apply h.congr
  intro n
  change defect (U (depth n) (slots n) - (a n : AddMonoid.End (Core n))) =
    defect (repeatFrame I (U (depth n) (slots n)) - (a n : AddMonoid.End (Alphabet I n)))
  rw [repeat_shift, defect_repeatFrame]

#print axioms regular
#print axioms integral_bijective
#print axioms shear_bijective
#print axioms cuber_bijective
#print axioms cuber_shear
#print axioms full_separation

end Graviterra.Shear
end

end ShearFrames
