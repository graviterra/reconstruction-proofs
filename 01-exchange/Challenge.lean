module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.Ultrafilter.Basic

-- Use the commutative ring structure on ZMod 2 for the binary frames,
-- as in Exchange. The padic imports also provide a field instance.
attribute [-instance] ZMod.instField

@[expose] public section

/-!
# Graviterra · Concrete Gaussian function quotient

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Each depth N is indexed by n = N − 1. A frame has eight exterior coordinates.
A block stores a finite additive group and its endomorphism. Adding one slot
duplicates the two four-coordinate halves, each with a fixed pair and a
triangular shear. The scalar ring is the inverse limit of the binary residues.
The field is its fraction field. These definitions use only Mathlib.
-/

noncomputable section
namespace Graviterra.Dyadic
open Function

abbrev Res (n : ℕ) := ZMod (2^n)

def reduce {m n : ℕ} (le : m ≤ n) : Res n →+* Res m :=
  ZMod.castHom (pow_dvd_pow 2 le) (Res m)

def ring : Subring (∀ n, Res n) where
  carrier := {x | ∀ m n (le : m ≤ n), reduce le (x n) = x m}
  zero_mem' := by intro m n le; exact map_zero _
  one_mem' := by intro m n le; exact map_one _
  add_mem' := by
    intro a b ha hb m n le
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (ha m n le) (hb m n le))
  neg_mem' := by
    intro a ha m n le
    exact (map_neg _ _).trans (congrArg Neg.neg (ha m n le))
  mul_mem' := by
    intro a b ha hb m n le
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha m n le) (hb m n le))

abbrev Int2 := ↥ring

def ev (n : ℕ) : Int2 →+* Res n where
  toFun x := x.val n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[ext] theorem ext {x y : Int2} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)

theorem lift_val {m n : ℕ} (le : m ≤ n) (x : Int2) :
    ((ev n x).val : Res m) = ev m x := by
  have h : reduce le (ev n x) = ev m x := x.property m n le
  rw [← h, ← map_natCast (reduce le), ZMod.natCast_zmod_val]

theorem witness {x : Int2} (hx : x ≠ 0) : ∃ k, ev k x ≠ 0 := by
  by_contra! h
  exact hx (ext fun i => (h i).trans (map_zero _).symm)

/-- No compatibility between the cofactors at different depths is required. -/
theorem cofactor {x : Int2} {k : ℕ} (h : ev k x ≠ 0) (n : ℕ) :
    ∃ r : Res n, ev n x * r = ((2^k : ℕ) : Res n) := by
  let a := ev n x
  have hg : Nat.gcd a.val (2^n) ∣ 2^k := by
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right a.val (2^n))
    rw [he]
    apply pow_dvd_pow
    by_contra! hkj
    have hd : 2^k ∣ a.val :=
      dvd_trans (pow_dvd_pow 2 hkj.le) (he ▸ Nat.gcd_dvd_left a.val (2^n))
    apply h
    rw [← lift_val (hkj.le.trans hj) x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨d,hd⟩ := hg
  exact ⟨a⁻¹ * d,by
    change a * (a⁻¹ * ↑d) = _
    rw [← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← hd]⟩

theorem torsion {x : Int2} (k : ℕ) (h : ∀ n, ((2^k : ℕ) : Res n) * ev n x = 0) :
    x = 0 := by
  apply ext
  intro m
  have hm := h (k + m)
  let a := (ev (k+m) x).val
  have hcast : ((2^k * a : ℕ) : Res (k+m)) = 0 := by
    rw [Nat.cast_mul, show (a : Res (k+m)) = ev (k+m) x from ZMod.natCast_zmod_val _]
    exact hm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rw [pow_add] at hd
  have ha : 2^m ∣ a := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : (0:ℕ)<2) k) hd
  rw [map_zero,← lift_val (Nat.le_add_left m k) x]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ha

instance : CharZero Int2 := by
  refine ⟨?_⟩
  intro a b h
  let m := max a b + 1
  have hm : max a b < 2^m := (Nat.lt_succ_self _).trans_le (Nat.lt_two_pow_self : m < 2^m).le
  have e := congrArg (ev m) h
  rw [map_natCast,map_natCast] at e
  have hv := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt ((le_max_left _ _).trans_lt hm),
       ZMod.val_natCast_of_lt ((le_max_right _ _).trans_lt hm)] at hv

instance : Nontrivial Int2 := ⟨0,1,fun e => by
  have he := congrArg (ev 1) e
  rw [map_zero,map_one] at he
  exact (by decide : (0 : Res 1) ≠ 1) he⟩

instance : NoZeroDivisors Int2 := by
  refine ⟨?_⟩
  intro x y h
  apply or_iff_not_imp_left.mpr
  intro hx
  obtain ⟨k,hk⟩ := witness hx
  apply torsion k
  intro n
  obtain ⟨r,hr⟩ := cofactor hk n
  rw [← hr,mul_comm (ev n x),mul_assoc,← map_mul,h,map_zero,mul_zero]

instance : IsDomain Int2 := NoZeroDivisors.to_isDomain _

abbrev Field2 := FractionRing Int2

end Graviterra.Dyadic
end

noncomputable section
namespace Graviterra.Shear
open Matrix Finset
section
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The direct sum of two endomorphisms, in product coordinates. -/
def diag (A : AddMonoid.End V) (B : AddMonoid.End W) : AddMonoid.End (V × W) where
  toFun z := (A z.1, B z.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

/-- Lower triangular block with repeated diagonal. -/
def pair (A C : AddMonoid.End V) : AddMonoid.End (V × V) where
  toFun z := (A z.1, A z.2 + C z.1)
  map_zero' := by simp
  map_add' u v := by simp [add_add_add_comm]

def plane (A : AddMonoid.End V) := pair A (2 • A)

abbrev Half (V : Type*) := (V × V) × (V × V)
abbrev Oct (V : Type*) := Half V × Half V

def half (A : AddMonoid.End V) : AddMonoid.End (Half V) :=
  diag (diag A A) (plane A)

def slot (A : AddMonoid.End V) : AddMonoid.End (Oct V) :=
  diag (half A) (half A)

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

abbrev depth (n : ℕ) := n + 1
def slots (n : ℕ) := 2 * (depth n)^4
abbrev Core (n : ℕ) := Stage (depth n) (slots n)
abbrev Alphabet (I : Type) (n : ℕ) := I → Core n

abbrev Site := Bool × Bool × Bool
abbrev Word (m : ℕ) := Fin m → Site
abbrev R (N : ℕ) := ZMod (2^N)
abbrev Mat (N : ℕ) := Matrix Site Site (R N)
abbrev Coords (N m : ℕ) := Word m → R N

end
variable {N m : ℕ}
variable {V : Type*} [AddCommGroup V]

/-- The matrix of the tensor product in the word basis. -/
def tp (m : ℕ) (B : Mat N) : Matrix (Word m) (Word m) (R N) :=
  Matrix.of fun y x => ∏ i, B (y i) (x i)

/-- Action on the actual ZMod coordinate functions. -/
def run (m : ℕ) (B : Mat N) : AddMonoid.End (Coords N m) where
  toFun := (tp m B).mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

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

def liftRead (g : V →+ Coords N m) : Oct V →+ Coords N (m+1) where
  toFun x := fun w => g (pick (w 0) x) (Fin.tail w)
  map_zero' := by funext w; simp
  map_add' x y := by funext w; simp

/-- A basis matrix and its inverse, repeated on every tensor slot. -/
structure Frame (N : ℕ) where
  basis : Mat N
  dual : Mat N
  right : basis * dual = 1
  left : dual * basis = 1


def signed (a : ℝ) (x : Bool) : ℝ := if x then a else -a

def triple (a b c : ℝ) (x : Site) : ℝ :=
  signed a x.1 + signed b x.2.1 + signed c x.2.2

abbrev Params (K : Type) := K × K × K × K
abbrev Test := Params ℝ

end Graviterra.Shear
namespace Graviterra.Gaussian
open Shear
namespace Binary
abbrev D := ZMod 2 × ZMod 2 × ZMod 2
abbrev Sym := D ≃ₗ[ZMod 2] D
end Binary

def occupancy : Site ≃ Site where
  toFun i := (i.2.1 ^^ i.2.2,i.2.2,i.1)
  invFun i := (i.2.2,i.1 ^^ i.2.1,i.2.1)
  left_inv := by rintro ⟨(_|_),(_|_),(_|_)⟩ <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_),(_|_)⟩ <;> rfl

end Graviterra.Gaussian
end

noncomputable section
namespace Graviterra.Reconstruction.ExchangeData

open Function Filter Shear Gaussian
open scoped Topology

/-- The 168 invertible frame changes of the binary three-space. -/
abbrev Index := Gaussian.Binary.Sym

/-- One independent component per frame, at depth n + 1. -/
abbrev E (n : ℕ) := Alphabet Index n

/-- Input tuples at the given depth. -/
abbrev Inputs (n : ℕ) := Fin (n + 1) → E n

/-- One function of all the inputs at every depth. -/
abbrev Raw := (n : ℕ) → Inputs n → E n

/-- The normalized logarithmic image size tends to zero along the chosen ultrafilter. -/
def negligible (u : Ultrafilter ℕ) (x : Raw) : Prop :=
  Tendsto (fun n => Real.log (Nat.card (Set.range (x n))) / Real.log (Nat.card (E n)))
    (u : Filter ℕ) (𝓝 0)

/-- Simultaneous shear in all slots of every frame. -/
def applyShear (x : Raw) : Raw :=
  fun n w i => Shear.U (depth n) (slots n) (x n w i)

/-- Ordinary multiplication at every depth by compatible binary residues. -/
def applyScalar (a : Graviterra.Dyadic.Int2) (x : Raw) : Raw :=
  fun n w => (a.val (depth n)).val • x n w

/-- Every local finite subgroup specifies an arithmetic predicate on the quotient. -/
def arithmetic {W : Type} [AddCommGroup W] (q : Raw →+ W) {K : Type}
    (P : Set (K → W)) : Prop :=
  ∃ L : (n : ℕ) → AddSubgroup (K → E n),
    {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = z} = P

def coordinates (N : ℕ) : (m : ℕ) → Stage N m →+ Coords N m :=
  Nat.rec (motive := fun m => Stage N m →+ Coords N m)
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ g => liftRead g)

/-- On each word of exterior coordinates the signed occupancy score must reach
the chosen threshold for a nonzero coefficient. -/
def cut {W : Type} [AddCommGroup W] (q : Raw →+ W)
    (B : (n : ℕ) → Index → Frame (depth n)) (p : ℕ → Index → Test) (K : Type) :
    Set (K → W) :=
  {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
    (∀ n w k i, ∀ a : Word (slots n),
      (∑ j, triple (p n i).1 (p n i).2.1 (p n i).2.2.1 (occupancy (a j))) /
        Real.sqrt (slots n) < (p n i).2.2.2 →
          Shear.run (slots n) (B n i).dual (coordinates (depth n) (slots n) (f n w k i)) a = 0) ∧
      (fun k => q (fun n w => f n w k)) = z}

/-- A graph in two ordered coordinates. -/
def graph {W : Type} (X : W → W) : Set (Bool → W) := {x | X (x false) = x true}

/-- Centrality in a given collection of arithmetic graphs. -/
def central {W : Type} (A : Set (Bool → W) → Prop) (X : W → W) : Prop :=
  A (graph X) ∧ ∀ Y : W → W, A (graph Y) → ∀ x, X (Y x) = Y (X x)

open Graviterra.Dyadic

/-- On the original Gaussian quotient the tensor shear is maximally separated from
all ordinary multipliers, all central operators and all operators with observed
graphs. A single rational involution exchanges the shear and any given multiplier
outside one countable set, preserving all labelled observations in every finite power.
It also reverses the two centrality roles and commutes with every partial frame selector. -/
theorem gaussian_exchange (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (M : Field2 →+* AddMonoid.End W)
      (L : Index → W → W) (F : (Index → Option Index) → W → W) (D : (K : Type) → [Fintype K] → Set (K → W) → Prop),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, U (q x) = q (applyShear x)) ∧
      (∀ a : Int2, ∀ x, M (algebraMap Int2 Field2 a) (q x) = q (applyScalar a x)) ∧
      (∀ g x, L g (q x) = q (fun n w h => x n w (g⁻¹ * h))) ∧
      (∀ e x, F e (q x) = q (fun n w h => (e h).elim 0 (x n w))) ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P) ∧
      arithmetic q (graph U) ∧ ¬ D Bool (graph U) ∧
      (∀ c, central (arithmetic q) (M c) ∧ Bijective (fun x => M c x - U x)) ∧
      (∀ Y, D Bool (graph Y) ∨ central (arithmetic q) Y → Bijective (fun x => Y x - U x)) ∧
      ∃ bad : Set Field2, bad.Countable ∧
        (∀ c, c ∉ bad ↔ ∃ j : W ≃ₗ[ℚ] W, (∀ x, j (U x) = M c (j x)) ∧
          ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v, v ∈ P ↔ j ∘ v ∈ P) ∧
        ∀ c ∉ bad, ∃ J : W ≃ₗ[ℚ] W,
        Involutive J ∧ (∀ x, J (U x) = M c (J x)) ∧ (∀ x, J (M c x) = U (J x)) ∧
        (∀ e x, J (F e x) = F e (J x)) ∧
        (∀ g x, J (L g x) = L g (J x)) ∧
        (∀ K [Fintype K] P, D K P → (fun v => J ∘ v) '' P = P) ∧
        ¬ central (arithmetic q) U ∧
        let alt := fun P : Set (Bool → W) => arithmetic q ((fun v => J ∘ v) '' P)
        central alt U ∧ ¬ central alt (M c) := by
  sorry

end Graviterra.Reconstruction.ExchangeData
end

@[expose] public section
noncomputable section
namespace Graviterra.Dyadic

theorem padic_coordinates :
    ∃ (i : Int2 ≃+* ℤ_[2]) (f : Field2 ≃+* ℚ_[2]),
      (∀ x n, PadicInt.toZModPow n (i x) = ev n x) ∧
      ∀ x, f (algebraMap Int2 Field2 x) = algebraMap ℤ_[2] ℚ_[2] (i x) := by
  sorry

end Graviterra.Dyadic
end

@[expose] public section
noncomputable section
namespace Graviterra.Shear

variable {V : Type*} [AddCommGroup V]

def step (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (V × V) where
  toFun z := (A z.1, a • A z.2 + b • A z.1)
  map_zero' := by simp
  map_add' u v := by simp [smul_add, add_add_add_comm]

def affineHalf (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (Half V) :=
  diag (step A a 0) (step A a b)

def affineSlot (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (Oct V) :=
  diag (affineHalf A a b) (affineHalf A a b)

def T (N : ℕ) (a b : ℤ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => affineSlot (T N a b m) a b

def L (N m : ℕ) := T N 3 0 m

end Graviterra.Shear
end

@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian Module

abbrev Plane (N : ℕ) := Fin 3 → R N
abbrev Exterior (N : ℕ) := ExteriorAlgebra (R N) (Plane N)
abbrev Powers (N m : ℕ) := PiTensorProduct (R N) (fun _ : Fin m => Exterior N)

def unitVector (N : ℕ) := Pi.basisFun (R N) (Fin 3)

def monomial (N : ℕ) (i : Site) : Exterior N :=
  let e := ExteriorAlgebra.ι (R N) (M := Plane N) ∘ unitVector N
  (if (occupancy i).1 then e 0 else 1) * (if (occupancy i).2.1 then e 1 else 1) *
    (if (occupancy i).2.2 then e 2 else 1)

def change (N : ℕ) (c d : ℤ) : Plane N →ₗ[R N] Plane N :=
  (unitVector N).constr (R N) (fun j =>
    if j = 0 then unitVector N 0 + (2 * (d : R N)) • unitVector N 1 else
    if j = 1 then (1 + 2 * (c : R N)) • unitVector N 1 else unitVector N 2)

def repeated (m : ℕ) {N : ℕ} (f : Exterior N →ₗ[R N] Exterior N) :
    Powers N m →ₗ[R N] Powers N m :=
  PiTensorProduct.map (fun _ : Fin m => f)

/-- A component really is a tensor power of the exterior algebra. Every
word coordinate, every frame matrix and both operators are transported. -/
theorem exterior_tensor (N m : ℕ) :
    ∃ (b : Basis Site (R N) (Exterior N))
      (p : Basis (Word m) (R N) (Powers N m)) (e : Stage N m ≃+ Powers N m),
      (∀ i, b i = monomial N i) ∧
      (∀ w, p w = PiTensorProduct.tprod (R N) (fun i => monomial N (w i))) ∧
      (∀ x, p.equivFun (e x) = coordinates N m x) ∧
      (∀ (B : Mat N) x, p.equivFun (repeated m (Matrix.toLin b b B) (e x)) =
        Shear.run m B (coordinates N m x)) ∧
      (∀ x, e (U N m x) = repeated m (ExteriorAlgebra.map (change N 0 1)).toLinearMap (e x)) ∧
      (∀ x, e (L N m x) = repeated m (ExteriorAlgebra.map (change N 1 0)).toLinearMap (e x)) := by
  sorry

end Graviterra.Reconstruction.ExchangeData
end

@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian

abbrev Rank (W : Type) := (K : Type) → Set (K → W) → ℝ

def calibrated {W : Type} [AddCommGroup W] (u : Ultrafilter ℕ) (q : Raw →+ W) (R : Rank W) :=
  ∀ (K : Type) [Fintype K] (L : (n : ℕ) → AddSubgroup (K → E n)),
    R K {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = z} =
    limUnder (u : Filter ℕ) (fun n => Real.log (Nat.card (L n)) / Real.log (Nat.card (E n)))

def put {I W : Type} (u : I → W) (t : W) : Option I → W
  | none => t
  | some i => u i

def addition (W : Type) [AddCommGroup W] : Set (Option Bool → W) :=
  {u | u (some false) + u (some true) = u none}

abbrev Pairing (W : Type) := (I : Type) → Set (I → W) → Set (I → W) → Prop

structure Correspondence {W : Type} [AddCommGroup W] [Module ℚ W]
    (q : Raw →+ W) (R : Rank W) (τ : Pairing W) : Prop where
  labels : ∀ {I : Type} [Fintype I] {P Q}, τ I P Q →
    arithmetic q P ∧ arithmetic q Q ∧ R I P = R I Q
  full : ∀ {I : Type} [Fintype I], τ I Set.univ Set.univ
  cap : ∀ {I : Type} [Fintype I] {P Q P' Q'}, τ I P Q → τ I P' Q' →
    τ I (P ∩ P') (Q ∩ Q')
  sub : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Option J) {P Q}, τ I P Q →
    τ J {v | put v 0 ∘ f ∈ P} {v | put v 0 ∘ f ∈ Q}
  drop : ∀ {I : Type} [Fintype I] {P Q}, τ (Option I) P Q →
    τ I {u | ∃ v, put u v ∈ P} {u | ∃ v, put u v ∈ Q}
  scalar : ∀ c : ℚ, τ Bool (graph (c • ·)) (graph (c • ·))
  add : τ (Option Bool) (addition W) (addition W)

/-- Paper 1, Lemma 7. One rational bijection transports every paired label. -/
theorem lift_correspondence (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (R : Rank W), Surjective q ∧
      (∀ x, q x = 0 ↔ negligible u x) ∧ calibrated u q R ∧
      ∀ τ : Pairing W, Correspondence q R τ → ∃ g : W ≃ₗ[ℚ] W,
        ∀ {I : Type} [Fintype I] {P Q : Set (I → W)}, τ I P Q → (fun x => g ∘ x) '' P = Q := by
  sorry

end Graviterra.Reconstruction.ExchangeData
end

@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian

abbrev Labels (W : Type) := (I : Type) → Set (I → W) → Prop
abbrev Selectors (W : Type) := (Index → Option Index) → W → W

variable {W : Type} [AddCommGroup W] [Module ℚ W]
  {q : Raw →+ W} {R : Rank W} {D : Labels W}

/-- Primitive linear operations, rational equations and rank closure inside arithmetic labels. -/
structure Laws (q : Raw →+ W) (R : Rank W) (D : Labels W) : Prop where
  each : ∀ {I : Type} [Fintype I] {P}, D I P → arithmetic q P
  full : ∀ {I : Type} [Fintype I], D I Set.univ
  cap : ∀ {I : Type} [Fintype I] {P Q}, D I P → D I Q → D I (P ∩ Q)
  sub : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Option J) {P}, D I P →
    D J {v | put v 0 ∘ f ∈ P}
  drop : ∀ {I : Type} [Fintype I] {P}, D (Option I) P → D I {u | ∃ v, put u v ∈ P}
  diag : D Bool {u | u false = u true}
  scalar : ∀ c : ℚ, D Bool (graph (c • ·))
  add : D (Option Bool) (addition W)
  closed : ∀ {I : Type} [Fintype I] {P}, arithmetic q P →
    (∀ ε : ℝ, 0 < ε → ∃ Q, D I Q ∧ R I P + R I Q - 2 * R I (P ∩ Q) < ε) → D I P

def Includes (D A : Labels W) :=
  ∀ {I : Type} [Fintype I] {P}, D I P → A I P

def Sensors (q : Raw →+ W) (F : Selectors W) (D : Labels W) :=
  (∀ B p I [Fintype I], D I (cut q B p I)) ∧ (∀ e, D Bool (graph (F e)))

def LeastDiagram (q : Raw →+ W) (R : Rank W) (F : Selectors W) (D : Labels W) :=
  Laws q R D ∧ Sensors q F D ∧ ∀ A, Laws q R A → Sensors q F A → Includes D A

end Graviterra.Reconstruction.ExchangeData
end

@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian Graviterra.Dyadic

variable {W : Type} [AddCommGroup W] [Module ℚ W]

/-- The intersection of all closed extensions containing all fixed ordinary graphs. -/
def WithOrdinary {C : Type} (q : Raw →+ W) (R : Rank W) (D : Labels W)
    (M : C → AddMonoid.End W) : Labels W :=
  fun I P => ∀ A, Laws q R A → Includes D A →
    (∀ c, A Bool (graph (M c))) → A I P

def readout {I J K : Type} (R : Rank W) (P : Set (I → W))
    (i o : J → I) (k : K → I) (X : W →+ W) : ℝ :=
  R K ((fun v : I → W => v ∘ k) '' {v ∈ P | v ∘ o - X ∘ (v ∘ i) = 0})

/-- Paper 1, Theorem 5. The domain may belong to the rank-closed extension
by the entire family of ordinary graphs. The constant one is attained. -/
theorem parameter_budget (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (R : Rank W) (D : Labels W) (F : Selectors W)
      (U : W →+ W) (M : Field2 →+* AddMonoid.End W),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧ calibrated u q R ∧
      (∀ e x, F e (q x) = q (fun n w h => (e h).elim 0 (x n w))) ∧
      LeastDiagram q R F D ∧
      (∀ x, U (q x) = q (applyShear x)) ∧
      (∀ a : Int2, ∀ x, M (algebraMap Int2 Field2 a) (q x) = q (applyScalar a x)) ∧
      (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P},
        WithOrdinary q R D M I P → ∀ (i o : J → I) (k : K → I) (s : Finset Field2),
        (∑ c ∈ s, |readout R P i o k (M c) - readout R P i o k U|) ≤
          R J ((fun v : I → W => v ∘ i) '' P)) ∧
      ∃ (P : Set (Bool → W)) (i o : Unit → Bool), D Bool P ∧
        R Unit ((fun v : Bool → W => v ∘ i) '' P) = 1 ∧
        |readout R P i o i (M 0) - readout R P i o i U| = 1 := by
  sorry

end Graviterra.Reconstruction.ExchangeData
end

@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian Graviterra.Dyadic

variable {W I J : Type} [AddCommGroup W] [Module ℚ W]
  {q : Raw →+ W} {R : Rank W} {D : Labels W}

def rationalMap [Fintype I] (a : J → I → ℚ) (v : I → W) : J → W :=
  fun j => ∑ i, a j i • v i

/-- The primitive rules include all finite rational matrix constructions. -/
theorem Laws.matrices (h : Laws q R D) [Fintype I] [Fintype J] (a : J → I → ℚ)
    {P P' : Set (I → W)} {Q : Set (J → W)} (hp : D I P) (hp' : D I P') (hq : D J Q) :
    D (I ⊕ J) {v | v ∘ Sum.inl ∈ P ∧ v ∘ Sum.inr ∈ Q} ∧
    D I {v | ∃ x ∈ P, ∃ y ∈ P', x + y = v} ∧
    D J (rationalMap a '' P) ∧ D I (rationalMap a ⁻¹' Q) ∧
    D I {v | rationalMap a v = 0} := by
  sorry

/-- The diagram is determined by the specified data in every finite arity. -/
theorem LeastDiagram.unique {A : Labels W} {F : Selectors W}
    (hD : LeastDiagram q R F D) (hA : LeastDiagram q R F A) [Fintype I] (P : Set (I → W)) :
    D I P ↔ A I P := by
  sorry

theorem least_exchange (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (M : Field2 →+* AddMonoid.End W)
      (L : Index → W → W) (F : (Index → Option Index) → W → W) (R : Rank W) (D : Labels W),
      calibrated u q R ∧ LeastDiagram q R F D ∧ Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, U (q x) = q (applyShear x)) ∧
      (∀ a : Int2, ∀ x, M (algebraMap Int2 Field2 a) (q x) = q (applyScalar a x)) ∧
      (∀ g x, L g (q x) = q (fun n w h => x n w (g⁻¹ * h))) ∧
      (∀ e x, F e (q x) = q (fun n w h => (e h).elim 0 (x n w))) ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P) ∧
      arithmetic q (graph U) ∧ ¬ D Bool (graph U) ∧
      (∀ c, central (arithmetic q) (M c) ∧ Bijective (fun x => M c x - U x)) ∧
      (∀ Y, D Bool (graph Y) ∨ central (arithmetic q) Y → Bijective (fun x => Y x - U x)) ∧
      ∃ bad : Set Field2, bad.Countable ∧
        (∀ c, c ∉ bad ↔ ∃ j : W ≃ₗ[ℚ] W, (∀ x, j (U x) = M c (j x)) ∧
          ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v, v ∈ P ↔ j ∘ v ∈ P) ∧
        ∀ c ∉ bad, ∃ J : W ≃ₗ[ℚ] W,
        Involutive J ∧ (∀ x, J (U x) = M c (J x)) ∧ (∀ x, J (M c x) = U (J x)) ∧
        (∀ e x, J (F e x) = F e (J x)) ∧
        (∀ g x, J (L g x) = L g (J x)) ∧
        (∀ K [Fintype K] P, D K P → (fun v => J ∘ v) '' P = P) ∧
        ¬ central (arithmetic q) U ∧
        let alt := fun P : Set (Bool → W) => arithmetic q ((fun v => J ∘ v) '' P)
        central alt U ∧ ¬ central alt (M c) := by
  sorry

end Graviterra.Reconstruction.ExchangeData
end
