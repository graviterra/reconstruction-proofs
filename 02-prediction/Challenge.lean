module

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
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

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
namespace Graviterra.Reconstruction.OperationalData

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

open MeasureTheory

/-- An arity-indexed collection of observations. -/
abbrev Obs (W : Type) := (K : Type) → [Fintype K] → Set (K → W) → Prop
abbrev Rank (W : Type) := (K : Type) → Set (K → W) → ℝ

/-- Every displayed rank on a label is fixed by the finite groups, including labels
with several representatives. -/
def calibrated {W : Type} [AddCommGroup W] (u : Ultrafilter ℕ) (q : Raw →+ W) (R : Rank W) :=
  ∀ (K : Type) [Fintype K] (L : (n : ℕ) → AddSubgroup (K → E n)),
    R K {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = z} =
    limUnder (u : Filter ℕ) (fun n => Real.log (Nat.card (L n)) / Real.log (Nat.card (E n)))

def stable {W : Type} (D : Obs W) (X : W → W) : Prop :=
  ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v ∈ P, X ∘ v ∈ P

def orbit {W : Type} [AddCommGroup W] [Module ℚ W] (D : Obs W) (X Y : W →+ W) : Prop :=
  ∃ J : W ≃ₗ[ℚ] W, (∀ x, J (X x) = Y (J x)) ∧
    ∀ {K : Type} [Fintype K] {P : Set (K → W)}, D K P → ∀ v, v ∈ P ↔ J ∘ v ∈ P

/-- Nonnegative constants that control every observed quotient test.
The first summand is the input and the second is the output. -/
def admissibleRates {W : Type} [AddCommGroup W] (R : Rank W) (D : Obs W) (X : W →+ W) :
    Set ℝ :=
  {a : ℝ | 0 ≤ a ∧
    ∀ (J : Type) [Fintype J] (B : Set (J ⊕ J → W)) (Z : Set (J → W)),
      D (J ⊕ J) B → D J Z →
      (∀ v ∈ B, v ∘ Sum.inl = 0 → v ∘ Sum.inr ∈ Z) →
      {v | v ∘ Sum.inl ∈ Z ∧ v ∘ Sum.inr ∈ Z} ⊆ B →
      let start := fun v : J ⊕ J → W => v ∘ Sum.inl
      let hits := {v ∈ B | (fun j => v (Sum.inr j) - X (v (Sum.inl j))) = 0}
      R J (start '' hits) - R J Z ≤ a * (R J (start '' B) - R J Z)}

/-- For arithmetic marks preserving the observations, the theorem below shows
that this infimum belongs to the set of admissible constants. -/
def operational {W : Type} [AddCommGroup W] (R : Rank W) (D : Obs W) (X : W →+ W) :=
  sInf (admissibleRates R D X)

/-- The observable integer data and the class of marks under comparison. -/
def matchesGrid {W : Type} [AddCommGroup W] (q : Raw →+ W) (D : Obs W)
    (F : AddMonoid.End W → ℝ → ℝ) (X : AddMonoid.End W) : Prop :=
  Bijective X ∧ arithmetic q (graph X) ∧ stable D X ∧
    ∀ n : ℕ, F X ((n:ℝ)+1) = max (((n:ℝ)+1)*(5/6)-2) 0

/-- A trajectory contributes only if all consecutive steps follow X.
The two terms in the cost are the ranks of the prefix and of the whole predicate. -/
def gain {W : Type} [AddCommGroup W] (R : Rank W) (X : W →+ W) (n : ℕ) (t : ℝ) (J : Type)
    (P : Set (Fin (n+2) × J → W)) : ℝ :=
  let first := fun e : Fin (n+1) × J => (e.1.castSucc,e.2)
  let last := fun e : Fin (n+1) × J => (e.1.succ,e.2)
  let trajectories := {z ∈ P | (fun e => z (last e) - X (z (first e))) = 0}
  ((n:ℝ)+1+t) * R _ trajectories -
    ((1-t) * R _ ((fun z => z ∘ first) '' P) + t * R _ P)

/-- A subprobability degree law, its exact prediction formula at every width,
the graph and orbit tests, and the onset defining the prediction rate. -/
def profile {W : Type} [AddCommGroup W] [Module ℚ W] (R : Rank W) (D : Obs W)
    (U X : W →+ W) (F : ℝ → ℝ) (r : ℝ) (μ : Measure ℝ) : Prop :=
  μ (Set.Iio 1) = 0 ∧ μ Set.univ ≤ 1 ∧ (∀ x, F x = ∫ d, max (x-d) 0 ∂μ) ∧
  (∀ n : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ (J : Type) [Fintype J],
    IsGreatest {v | ∃ P, D (Fin (n+2) × J) P ∧ gain R X n t J P = v}
      ((Fintype.card J : ℝ) * F ((n:ℝ)+1+t))) ∧
  (∀ x, μ (Set.Iio x) = 0 ↔ x * r ≤ 1) ∧
  (D Bool (graph X) ↔ μ = Measure.dirac 1) ∧
  IsLeast {a : ℝ | ∃ P, D Bool P ∧
    R Bool P + R Bool (graph X) - 2 * R Bool (P ∩ graph X) = a} (1 - F 2) ∧
  (orbit D U X ↔ μ = 0) ∧ (r = 0 ↔ μ = 0)

abbrev Param := Set.Icc (5/12:ℝ) (1/2)

/-- The marked degree law and the full continuum of distinct prediction rates
with identical integer readings in one orbit of the original Gaussian geometry. -/
theorem gaussian_extended (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nat.card Index = 168 ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (U : W →+ W) (D : Obs W) (R : Rank W)
      (F : AddMonoid.End W → ℝ → ℝ) (r : AddMonoid.End W → ℝ)
      (T : Param → AddMonoid.End W),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧
      (∀ x, U (q x) = q (applyShear x)) ∧ calibrated u q R ∧
      (∀ B p K [Fintype K], D K (cut q B p K)) ∧
      (∀ K [Fintype K] P, D K P → arithmetic q P) ∧
      (∀ X : W →+ W, arithmetic q (graph X) → stable D X →
        ∃! μ, profile R D U X (F X) (r X) μ) ∧
      (∀ X : W →+ W, arithmetic q (graph X) → stable D X →
        1 ∈ admissibleRates R D X ∧ IsLeast (admissibleRates R D X) (r X) ∧
        0 ≤ r X ∧ r X ≤ 1 ∧ r X = operational R D X) ∧
      (∀ a : ℝ, (∃ X, matchesGrid q D F X ∧ r X = a) ↔ a ∈ Param) ∧
      (∀ x y : ℝ, (∃ X, matchesGrid q D F X ∧ F X x = y) ↔
        y ∈ Set.Icc (max (x*(5/6)-2) 0) (max (x*(1/2)-1) 0 + max (x*(1/3)-1) 0)) ∧
      (∀ b : Param, ∀ a : ℝ, (∃ X, matchesGrid q D F X ∧ orbit D (T b) X ∧ r X = a) ↔
        a ∈ Param) ∧
      (∀ b : Param, ∀ x y : ℝ, (∃ X, matchesGrid q D F X ∧ orbit D (T b) X ∧ F X x = y) ↔
        y ∈ Set.Icc (max (x*(5/6)-2) 0) (max (x*(1/2)-1) 0 + max (x*(1/3)-1) 0)) ∧
      Injective T ∧ (∀ a b, orbit D (T a) (T b)) ∧
      ∀ a : Param, Bijective (T a) ∧ arithmetic q (graph (T a)) ∧ stable D (T a) ∧
        r (T a) = a.val ∧ (∀ x, F (T a) x = max (x*a.val-1) 0 + max (x*(5/6-a.val)-1) 0) ∧
        (∀ n : ℕ, F (T a) ((n:ℝ)+1) = max (((n:ℝ)+1)*(5/6)-2) 0) ∧
        F (T a) (12/5) = 12/5*a.val-1 := by
  sorry

end Graviterra.Reconstruction.OperationalData
end
