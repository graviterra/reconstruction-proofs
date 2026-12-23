module
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Order.IsLUB

/-!
# Graviterra · Universal fractional prediction on complete ranked systems
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General
abbrev Word (W : Type) (n : ℕ) := Fin (n+2) → W
namespace Reach
open Filter Topology
variable {E V : Type} [AddCommGroup E] [AddCommGroup V]

structure Rank (E : Type) [AddCommGroup E] where
  good : AddSubgroup E → Prop
  r : AddSubgroup E → ℝ
  base : good ⊥
  zero : r ⊥ = 0
  meet : ∀ {P Q}, good P → good Q → good (P ⊓ Q)
  join : ∀ {P Q}, good P → good Q → good (P ⊔ Q)
  strict : ∀ {P Q}, good P → good Q → P < Q → r P < r Q
  modular : ∀ {P Q}, good P → good Q → r (P ⊔ Q) + r (P ⊓ Q) = r P + r Q

structure Linear (M : Rank E) (N : Rank V) (f : E →+ V) : Prop where
  kernel : M.good f.ker
  image : ∀ {P}, M.good P → N.good (P.map f)
  pre : ∀ {Q}, N.good Q → M.good (Q.comap f)
  nullity : ∀ {P}, M.good P → M.r P = N.r (P.map f) + M.r (P ⊓ f.ker)

def success (P : AddSubgroup E) (B A : E →+ V) (T : V →+ V) :=
  P ⊓ (A - T.comp B).ker

def distance (N : Rank V) (X Y : AddSubgroup V) :=
  N.r X + N.r Y - 2 * N.r (X ⊓ Y)

structure Catalogue (N : Rank V) where
  old : AddSubgroup V → Prop
  named : ∀ {P}, old P → N.good P
  top : old ⊤
  zero : old ⊥
  meet : ∀ {P Q}, old P → old Q → old (P ⊓ Q)
  join : ∀ {P Q}, old P → old Q → old (P ⊔ Q)
  complete : ∀ Y : ℕ → AddSubgroup V, (∀ n, old (Y n)) →
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, distance N (Y m) (Y n) < ε) →
    ∃ Z, old Z ∧ Tendsto (fun n => distance N (Y n) Z) atTop (𝓝 0)

variable {M : Rank E} {N : Rank V}
structure Map (C : Catalogue M) (D : Catalogue N) (f : E →+ V) : Prop extends Linear M N f where
  project : ∀ {P}, C.old P → D.old (P.map f)
  pull : ∀ {Q}, D.old Q → C.old (Q.comap f)

variable {W : Type} [AddCommGroup W] {I J : Type}

def select (W : Type) [AddCommGroup W] (f : J → I) : (I → W) →+ (J → W) where
  toFun v := v ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

def diag (X : W →+ W) (I : Type) : (I → W) →+ (I → W) where
  toFun v := X ∘ v
  map_zero' := by funext i; exact X.map_zero
  map_add' v w := by funext i; exact X.map_add (v i) (w i)

structure System (W : Type) [AddCommGroup W] where
  R : ∀ I : Type, [Fintype I] → Rank (I → W)
  D : ∀ I : Type, [Fintype I] → Catalogue (R I)
  coord : ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → I), Map (D I) (D J) (select W f)
  unit : ∀ (I : Type) [Fintype I], (R I).r ⊤ = Fintype.card I

abbrev front (W : Type) [AddCommGroup W] (n : ℕ) : Word W n →+ (Fin (n+1) → W) :=
  select W Fin.castSucc

abbrev back (W : Type) [AddCommGroup W] (n : ℕ) : Word W n →+ (Fin (n+1) → W) :=
  select W Fin.succ

def track (X : W →+ W) (n : ℕ) := (back W n - (diag X _).comp (front W n)).ker

def allOf {V : Type} [AddCommGroup V] (A : J → AddSubgroup V) : AddSubgroup V where
  carrier := {v | ∀ j, v ∈ A j}
  zero_mem' j := (A j).zero_mem
  add_mem' h g j := (A j).add_mem (h j) (g j)
  neg_mem' h j := (A j).neg_mem (h j)

def slice (W : Type) [AddCommGroup W] (j : J) : (J × I → W) →+ (I → W) :=
  select W (Prod.mk j)

def parallel (J : Type) (P : AddSubgroup (I → W)) :=
  allOf fun j : J => P.comap (slice W j)

variable {S : System W}
def duo {V : Type} (x y : J → V) : Bool × J → V := fun a => if a.1 then y a.2 else x a.2
structure Probe (S : System W) where
  J : Type
  [finite : Fintype J]
  Z : AddSubgroup (J → W)
  R : AddSubgroup (Bool × J → W)
  z : (S.D J).old Z
  r : (S.D _).old R
  square : parallel Bool Z ≤ R
  vert : ∀ y, duo 0 y ∈ R ↔ y ∈ Z

attribute [instance] Probe.finite

namespace Probe
variable (q : Probe S)

abbrev B := slice W (I := q.J) false
abbrev A := slice W (I := q.J) true

def inputs := q.R.map q.B
def correct (X : W →+ W) := (success q.R q.B q.A (diag X _)).map q.B
def budget := (S.R _).r q.inputs - (S.R _).r q.Z
def wins (X : W →+ W) := (S.R _).r (q.correct X) - (S.R _).r q.Z

end Probe

def admissible (S : System W) (X : W →+ W) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ q : Probe S, q.wins X ≤ c * q.budget}

def prediction (S : System W) (X : W →+ W) := sInf (admissible S X)

def pos {k : ℕ} (i : Fin k) : J → J × Fin k := fun j => (j,i)
def sample {k : ℕ} (W : Type) [AddCommGroup W] (i : Fin k) :
    (J × Fin k → W) →+ (J → W) := select W (pos i)
def shorten (k : ℕ) : J × Fin (k+1) → J × Fin (k+2) :=
  fun z => (z.1,z.2.castSucc)

def contrast (W : Type) [AddCommGroup W] (i j k : I) : (I → W) →+ (Fin 2 → W) where
  toFun v := fun t => if t = 0 then v i else v j - v k
  map_zero' := by funext a; simp
  map_add' v w := by
    funext a
    change (if a = 0 then v i + w i else (v j + w j) - (v k + w k)) = _
    by_cases h : a = 0
    · simp [h]
    simp [h,add_sub_add_comm]

def Contrast (S : System W) := ∀ {I : Type} [Fintype I] (i j k : I)
  {P : AddSubgroup (Fin 2 → W)}, (S.R _).good P → (S.R I).good (P.comap (contrast W i j k))

def accepted (X : W →+ W) (n : ℕ) (P : AddSubgroup (J × Fin (n+2) → W)) :=
  (P ⊓ parallel J (track X n)).map (sample W (0 : Fin (n+2)))

variable [Fintype J]

def value (S : System W) (X : W →+ W) (n : ℕ) (x : ℝ)
    (P : AddSubgroup (J × Fin (n+2) → W)) :=
  let t := x - ((n:ℝ)+1)
  x * (S.R J).r (accepted X n P) -
    ((1-t) * (S.R _).r (P.map (select W (shorten n))) + t * (S.R _).r P)

variable {K : Type} [Fintype K]
def record (S : System W) (P : AddSubgroup (I → W)) (b a : J → I) (l : K → I) (X : W →+ W) :=
  (S.R _).r ((success P (select W b) (select W a) (diag X _)).map (select W l))

end Reach
end Graviterra.General
end
noncomputable section
namespace Graviterra.General.Reach
open Filter Topology Set MeasureTheory

def scalarValue {W : Type} [AddCommGroup W] (S : System W) (X : W →+ W) (n : ℕ)
    (x : ℝ) (P : AddSubgroup (Fin (n+2) → W)) :=
  x * (S.R _).r (P ⊓ track X n) + ((n:ℝ)+(1+1)-x) * (S.R _).r (P ⊓ (front W n).ker)
    - (S.R _).r P

def Observes {W : Type} [AddCommGroup W] (S : System W) (X : W →+ W) :=
  (S.R _).good (track X 0) ∧
    ∀ {I : Type} [Fintype I] {P}, (S.D I).old P → ∀ v ∈ P, diag X I v ∈ P

/-- The degree law on any complete rank diagram of finite powers.
The width maximum uses the successful inputs and the prefix cost.
Prediction is the genuine infimum over all observed quotient tests.
The avoiding reference is needed only for the final two conclusions. -/
theorem degree_law {W : Type} [AddCommGroup W] (S : System W)
    (s : Contrast S) (X : W →+ W) (h : Observes S X) :
    (∀ v : Fin 2 → W, v ∈ track X 0 ↔ v 1 = X (v 0)) ∧
    (∀ (J : Type) (n : ℕ) (P : AddSubgroup (J × Fin (n+2) → W)) (x : J → W),
      x ∈ accepted X n P ↔ (fun p => X^[p.2.val] (x p.1)) ∈ P) ∧
    (∀ q : Probe S, (∀ x, x ∈ q.inputs ↔ ∃ y, duo x y ∈ q.R) ∧
      (∀ x, x ∈ q.correct X ↔ duo x (diag X _ x) ∈ q.R) ∧
      0 ≤ q.wins X ∧ q.wins X ≤ q.budget) ∧
    IsLeast (admissible S X) (prediction S X) ∧ prediction S X ≤ 1 ∧
    ∃ G : ℝ → ℝ, (∀ x ≤ 1, G x = 0) ∧ ConvexOn ℝ univ G ∧ Monotone G ∧
      (∀ x y, x ≤ y → G y - G x ≤ y-x) ∧
      (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∃ P, (S.D (Fin (n+2))).old P ∧ scalarValue S X n x P = G x ∧
          (∀ Q, (S.D _).old Q → scalarValue S X n x Q ≤ G x) ∧
          ∀ Q, (S.D _).old Q → G x ≤ scalarValue S X n x Q → Q ≤ P) ∧
      (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∀ (J : Type) [Fintype J],
          IsGreatest {y : ℝ | ∃ P, (S.D (J × Fin (n+2))).old P ∧ value S X n x P = y}
            (Fintype.card J * G x)) ∧
      (∃ μ : Measure ℝ, μ (Iio 1) = 0 ∧ μ univ ≤ 1 ∧
        (∀ x, G x = ∫ t, max (x-t) 0 ∂μ) ∧
        (∀ ν : Measure ℝ, ν (Iio 1) = 0 → ν univ ≤ 1 →
          (∀ x, G x = ∫ t, max (x-t) 0 ∂ν) → ν = μ) ∧
        ((S.D _).old (track X 0) ↔ μ = Measure.dirac 1)) ∧
      IsLeast {d : ℝ | ∃ P, (S.D _).old P ∧ distance (S.R _) P (track X 0) = d}
        (1 - G 2) ∧
      ∀ U : W →+ W, Observes S U → prediction S U = 0 →
        (∀ x, G x = 0 ↔ x * prediction S X ≤ 1) ∧
        ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
          (P : AddSubgroup (I → W)), (S.D I).old P →
          ∀ (b a : J → I) (l : K → I) (x : ℝ), 1 ≤ x →
            x * |record S P b a l X - record S P b a l U| ≤
              (S.R J).r (P.map (select W b)) + Fintype.card J * G x := by
  sorry
end Graviterra.General.Reach
end

noncomputable section
namespace Graviterra.General.Reach.Signal
open Filter Topology
variable {W : Type} [AddCommGroup W] {S : System W} {I : Type} [Fintype I]

def Decreasing (S : System W) :=
  ∀ {I : Type} [Fintype I] (Y : ℕ → AddSubgroup (I → W)),
    (∀ n, (S.D I).old (Y n)) → Antitone Y → (S.D I).old (⨅ n, Y n)

def close (S : System W) (A : Set (I → W)) :=
  sInf {P : AddSubgroup (I → W) | (S.D I).old P ∧ A ⊆ P}

end Graviterra.General.Reach.Signal
end
noncomputable section
namespace Graviterra.General.Reach.Signal
variable {W : Type} [AddCommGroup W] {S : System W} {I J K : Type}

abbrev Family (W : Type) [AddCommGroup W] (K : Type) := (W →+ W) → AddSubgroup (K → W)

def Preserves (S : System W) (T : W →+ W) :=
  ∀ {I : Type} [Fintype I] {P}, (S.D I).old P → ∀ v ∈ P, diag T I v ∈ P

def trail (T : W →+ W) (y : K → W) (n : ℕ) : K × Fin (n+1) → W :=
  fun p => T^[p.2.val] (y p.1)

def witness (P : AddSubgroup (I → W)) (b a : J → I) : Family W I :=
  fun T => success P (select W b) (select W a) (diag T _)

def response (P : AddSubgroup (I → W)) (b a : J → I) (l : K → I) : Family W K :=
  fun T => (witness P b a T).map (select W l)

def Presents (S : System W) (F : Family W K) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (P : AddSubgroup (I → W))
    (b a : J → I) (l : K → I), (S.D I).old P ∧ response P b a l = F

variable [Fintype K]

def hull (S : System W) (F : Family W K) (n : ℕ) :=
  close S {v | ∃ T : W →+ W, Preserves S T ∧ ∃ y ∈ F T, trail T y n = v}

def size (S : System W) (F : Family W K) (n : ℕ) := (S.R _).r (hull S F n)
def score (S : System W) (F : Family W K) (U : W →+ W) := (S.R _).r (F U)
def cost (S : System W) (U : W →+ W) (F : Family W K) :=
  ⨆ n : ℕ, size S F n - ((n:ℝ)+1) * score S F U
def net (S : System W) (U X : W →+ W) (F : Family W K) (q : ℝ) :=
  q * (score S F X - score S F U) - cost S U F

def shift (n : ℕ) : K × Fin (n+1) → K × Fin (n+2) := fun p => (p.1,p.2.succ)

def initial (n : ℕ) (P : AddSubgroup (K × Fin (n+2) → W)) : Family W K :=
  response P (shorten n) (shift n) (pos (Fin.castSucc (0 : Fin (n+1))))

end Graviterra.General.Reach.Signal
end
noncomputable section
namespace Graviterra.General.Reach.Signal
open Filter Topology

/-- Readout optimization with the cost defined by the observed hull of
all preserving endomorphisms. The value z is fixed by the trajectory
maximum at width one. At every output width the optimal readout earns
the same multiple of z, attained by a first-coordinate readout. -/
theorem readout_optimization {W : Type} [AddCommGroup W] (S : System W)
    (s : Contrast S) (c : Decreasing S) (X U : W →+ W)
    (h : Observes S X) (k : Observes S U) (e : prediction S U = 0) :
    (∀ (K : Type) [Fintype K] (F : Family W K) (n : ℕ),
      (S.D _).old (hull S F n) ∧
      (∀ T, Preserves S T → ∀ y ∈ F T, trail T y n ∈ hull S F n) ∧
      ∀ P, (S.D _).old P → (∀ T, Preserves S T → ∀ y ∈ F T, trail T y n ∈ P) →
        hull S F n ≤ P) ∧
    (∀ (K : Type) [Fintype K] (F G : Family W K),
      (∀ T, Preserves S T → F T = G T) → (∀ n, hull S F n = hull S G n) ∧
        cost S U F = cost S U G) ∧
    (∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (P : AddSubgroup (I → W)), (S.D I).old P →
      ∀ (b a : J → I) (l : K → I),
        0 ≤ cost S U (response P b a l) ∧
        cost S U (response P b a l) ≤ (S.R J).r (P.map (select W b))) ∧
    (∀ (K : Type) [Fintype K] (F : Family W K), Presents S F →
      Antitone (fun n => size S F (n+1) - size S F n) ∧
      Tendsto (fun n => size S F (n+1) - size S F n) atTop (𝓝 (score S F U)) ∧
      Tendsto (fun n : ℕ => size S F n - ((n:ℝ)+1)*score S F U) atTop (𝓝 (cost S U F))) ∧
    (∀ (K : Type) [Fintype K] (n : ℕ) (P : AddSubgroup (K × Fin (n+2) → W)),
      (S.D _).old P → ∀ j ≥ n, size S (initial n P) j =
        cost S U (initial n P) + ((j:ℝ)+1)*score S (initial n P) U) ∧
    ∀ x : ℝ, 1 ≤ x → ∃ z : ℝ,
      (∀ (K : Type) [Fintype K],
        IsGreatest {y : ℝ | ∃ F : Family W K, Presents S F ∧ net S U X F x = y}
          (Fintype.card K * z)) ∧
      ∀ n : ℕ, (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 → ∀ (K : Type) [Fintype K],
        IsGreatest {y : ℝ | ∃ P, (S.D (K × Fin (n+2))).old P ∧ value S X n x P = y}
          (Fintype.card K * z) ∧
        ∃ P, (S.D (K × Fin (n+2))).old P ∧ Presents S (initial n P) ∧
          value S X n x P = Fintype.card K * z ∧
          net S U X (initial n P) x = Fintype.card K * z := by
  sorry
end Graviterra.General.Reach.Signal
end

/-! # Graviterra · Realizing arbitrary rational experiments with coordinate selections
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
open Filter Topology
variable {W I J K : Type} [AddCommGroup W] [Module ℚ W]

/-- A rational matrix acts on an arbitrary rational vector space. -/
def rationalRows (W : Type) [AddCommGroup W] [Module ℚ W] [Fintype I]
    (A : J → I → ℚ) : (I → W) →+ (J → W) where
  toFun v j := ∑ i, A j i • v i
  map_zero' := by funext j; simp
  map_add' v w := by funext j; simp [smul_add, Finset.sum_add_distrib]

/-- Only the indicated instances of matrix closure are needed. -/
structure MatrixClosure (S : System W) : Prop where
  project : ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℚ)
    {P : AddSubgroup (I → W)}, (S.D _).old P → (S.D _).old (P.map (rationalRows W A))
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℚ)
    {P : AddSubgroup (J → W)}, (S.R _).good P → (S.R _).good (P.comap (rationalRows W A))

/-- Decreasing limits in the ambient arithmetic metric are literal intersections. -/
def LiteralLimits (S : System W) :=
  ∀ {I : Type} [Fintype I] (Y : ℕ → AddSubgroup (I → W))
    (Z : AddSubgroup (I → W)), (∀ n, (S.R _).good (Y n)) →
    (S.R _).good Z → Antitone Y →
    Tendsto (fun n => distance (S.R I) (Y n) Z) atTop (𝓝 0) → Z = ⨅ n, Y n

variable {S : System W}

def tested [Fintype I] (P : AddSubgroup (I → W)) (B A : J → I → ℚ) (L : K → I → ℚ)
    (T : W →+ W) : AddSubgroup (K → W) :=
  (success P (rationalRows W B) (rationalRows W A) (diag T J)).map (rationalRows W L)

theorem matrix_rules (mat : MatrixClosure S) (lim : LiteralLimits S) :
    Contrast S ∧ Signal.Decreasing S := by
  sorry

theorem matrix_experiment (mat : MatrixClosure S)
    [Fintype I] [Fintype J] [Fintype K]
    (P : AddSubgroup (I → W)) (old : (S.D _).old P)
    (B A : J → I → ℚ) (L : K → I → ℚ) :
    Signal.Presents S (tested P B A L) ∧
    ∃ (Q : AddSubgroup ((J ⊕ J ⊕ K) → W)) (b a : J → (J ⊕ J ⊕ K))
      (l : K → (J ⊕ J ⊕ K)), (S.D _).old Q ∧
      Q.map (select W b) = P.map (rationalRows W B) ∧
      ∀ T, Signal.response Q b a l T = tested P B A L T := by
  sorry

/-- The same optimizing curve bounds all projected rational tests. -/
theorem matrix_bound (mat : MatrixClosure S) (lim : LiteralLimits S)
    (X U : W →+ W) (hX : Observes S X) (hU : Observes S U)
    (avoid : prediction S U = 0) :
    ∃ G : ℝ → ℝ, (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
      ∀ (J : Type) [Fintype J],
        IsGreatest {y : ℝ | ∃ P, (S.D (J × Fin (n+2))).old P ∧ value S X n x P = y}
          (Fintype.card J * G x)) ∧
      (∀ x, G x = 0 ↔ x * prediction S X ≤ 1) ∧
      ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
        (P : AddSubgroup (I → W)), (S.D I).old P →
        ∀ (B A : J → I → ℚ) (L : K → I → ℚ) (x : ℝ), 1 ≤ x →
          x * |(S.R K).r (tested P B A L X) - (S.R K).r (tested P B A L U)| ≤
            (S.R J).r (P.map (rationalRows W B)) + Fintype.card J * G x := by
  sorry


end Graviterra.General.Reach
end
