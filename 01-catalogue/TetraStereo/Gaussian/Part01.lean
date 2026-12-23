module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import TetraStereo.Gaussian.Part00

@[expose] public section

section ScalarTerms

/-!
# Graviterra — simultaneous normal form for two operator graphs

Every predicate is represented by one old predicate and finitely many
witnesses. Each witness has three entries for its input and the two
outputs in a chosen orientation. Unused outputs impose no restriction.
The proofs implement closure under conjunction, coordinate substitution
including zero, and projection. In particular all first-order tests
needed in the simultaneous lifting proof are in this normal form.
-/

noncomputable section
namespace Graviterra.ScalarTerms

open ScalarWitness ScalarPairs Set Function
variable {V I J : Type} [AddCommGroup V] {n m : ℕ}

abbrev Mark (n : ℕ) := Option Bool × Fin n
abbrev Sorts (I : Type) (n : ℕ) := I ⊕ Mark n

/-- The laws needed of the old parameters. -/
structure Old (V : Type) [AddCommGroup V] where
  has : {I : Type} → Set (I → V) → Prop
  full : ∀ {I : Type} [Fintype I], has (univ : Set (I → V))
  cap : ∀ {I : Type} [Fintype I] {P Q : Set (I → V)}, has P → has Q → has (P ∩ Q)
  sub : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Option J)
    {P : Set (I → V)}, has P → has {v : J → V | plug v 0 ∘ f ∈ P}
  drop : ∀ {I : Type} [Fintype I] {P : Set (Option I → V)}, has P →
    has {u | ∃ v, plug u v ∈ P}
  diag : has {u : Bool → V | u false = u true}

variable (D : Old V)

lemma Old.pull [Fintype I] [Fintype J] (f : I → J)
    {P : Set (I → V)} (h : D.has P) : D.has {v : J → V | v ∘ f ∈ P} :=
  D.sub (some ∘ f) h

def triple (X Y : V → V) (w : Fin n → V) : Mark n → V
  | (none,i) => w i
  | (some false,i) => X (w i)
  | (some true,i) => Y (w i)

def see (X Y : V → V) (P : Set (Sorts I n → V)) : Set (I → V) :=
  {u | ∃ w, Sum.elim u (triple X Y w) ∈ P}

def two (F : Bool → V → V) (P : Set (Sorts I n → V)) : Pair V I :=
  fun b => see (F b) (F (!b)) P

variable (F : Bool → V → V)

def term (R : Pair V I) : Prop :=
  ∃ (n : ℕ) (P : Set (Sorts I n → V)), D.has P ∧ R = two F P

lemma old [Fintype I] {P : Set (I → V)} (h : D.has P) : term D F (fun _ => P) := by
  refine ⟨0,_,D.pull (Sum.inl : I → Sorts I 0) h,?_⟩
  ext b u
  exact ⟨fun hu => ⟨0,hu⟩,fun ⟨_,hu⟩ => hu⟩

def along (f : I → Option J) : Sorts I n → Option (Sorts J n)
  | .inl i => (f i).map Sum.inl
  | .inr i => some (.inr i)

lemma along_apply (f : I → Option J) (u : J → V) (v : Mark n → V) :
    plug (Sum.elim u v) 0 ∘ along f = Sum.elim (plug u 0 ∘ f) v := by
  funext i
  rcases i with i|i
  · cases h : f i <;> simp [along, h, plug]
  rfl

lemma sub [Fintype I] [Fintype J] (f : I → Option J) {R : Pair V I} (h : term D F R) :
    term D F (fun b => {v | plug v 0 ∘ f ∈ R b}) := by
  obtain ⟨n,P,hp,rfl⟩ := h
  refine ⟨n,_,D.sub (along f) hp,?_⟩
  ext b u
  simp only [two, see, mem_ofPred_eq, along_apply]

lemma pull [Fintype I] [Fintype J] (f : I → J) {R : Pair V I} (h : term D F R) :
    term D F (subst f R) :=
  sub D F (some ∘ f) h

def weaken (f : Fin n → Fin m) : Sorts I n → Sorts I m :=
  Sum.map id (Prod.map id f)

omit [AddCommGroup V] in
lemma weaken_apply (X Y : V → V) (u : I → V) (w : Fin m → V) (f : Fin n → Fin m) :
    Sum.elim u (triple X Y w) ∘ weaken f = Sum.elim u (triple X Y (w ∘ f)) := by
  funext i
  rcases i with _|⟨_|(_|_),_⟩ <;> rfl

omit [AddCommGroup V] in
lemma merge (X Y : V → V) (P : Set (Sorts I n → V)) (Q : Set (Sorts I m → V)) :
    see X Y P ∩ see X Y Q = see X Y
      ({u : Sorts I (n+m) → V | u ∘ weaken (Fin.castAdd m) ∈ P} ∩
       {u | u ∘ weaken (Fin.natAdd n) ∈ Q}) := by
  ext u
  simp only [see, mem_inter_iff, mem_ofPred_eq, weaken_apply]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let w := Sum.elim a b ∘ (finSumFinEquiv (m := n) (n := m)).symm
    have h₁ : w ∘ Fin.castAdd m = a := by ext i; simp [w]
    have h₂ : w ∘ Fin.natAdd n = b := by ext i; simp [w]
    exact ⟨w,by rw [h₁,h₂]; exact ⟨ha,hb⟩⟩
  exact fun ⟨w,h₁,h₂⟩ => ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩

lemma conj [Fintype I] {R R' : Pair V I} (h : term D F R) (h' : term D F R') :
    term D F (cap R R') := by
  obtain ⟨n,P,hp,rfl⟩ := h
  obtain ⟨m,Q,hq,rfl⟩ := h'
  exact ⟨n+m,_,D.cap (D.pull (weaken (Fin.castAdd m)) hp)
    (D.pull (weaken (Fin.natAdd n)) hq), funext fun _ => merge _ _ _ _⟩

def shuffle : Sorts (Option I) n → Option (Sorts I n)
  | .inl none => none
  | .inl (some i) => some (.inl i)
  | .inr j => some (.inr j)

omit [AddCommGroup V] in
lemma shuffle_apply (u : I → V) (v : Mark n → V) (a : V) :
    plug (Sum.elim u v) a ∘ shuffle = Sum.elim (plug u a) v := by
  funext i
  rcases i with (_|_)|_ <;> rfl

lemma drop [Fintype I] {R : Pair V (Option I)} (h : term D F R) :
    term D F (forget R) := by
  obtain ⟨n,P,hp,rfl⟩ := h
  refine ⟨n,_,D.drop (D.pull shuffle hp),?_⟩
  ext b u
  simp only [forget, two, see, mem_ofPred_eq, shuffle_apply]
  exact exists_comm

def one (P : Bool → Set V) : Pair V Unit := fun b => {v | v () ∈ P b}

lemma direction [Fintype I] {R : Pair V (Option I)} (h : term D F R) :
    term D F (one (fun b => vert (R b))) := by
  let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
  have he (v : Unit → V) : plug v 0 ∘ f = plug (0 : I → V) (v ()) := by
    ext i
    cases i <;> rfl
  have hh := sub D F f h
  simp only [he] at hh
  exact hh

def pins (b : Bool) : Set (Sorts Bool 1 → V) :=
  {v | v (.inl false) = v (.inr (none,0))} ∩ {v | v (.inr (some b,0)) = v (.inl true)}

lemma pin_old (b : Bool) : D.has (pins (V := V) b) := by
  let x : Bool → Sorts Bool 1 := fun i => if i then .inr (none,0) else .inl false
  let y : Bool → Sorts Bool 1 := fun i => if i then .inl true else .inr (some b,0)
  exact D.cap (D.pull x D.diag) (D.pull y D.diag)

omit [AddCommGroup V] in
lemma pin_test (X Y : V → V) (b : Bool) :
    see X Y (pins b) = {u | (if b then Y else X) (u false) = u true} := by
  ext u
  cases b <;> simp only [see, pins, mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr,
    triple, Bool.false_eq_true, ↓reduceIte] <;> constructor
  · rintro ⟨w,h,h'⟩
    rwa [h]
  · intro h
    exact ⟨fun _ => u false,rfl,h⟩
  · rintro ⟨w,h,h'⟩
    rwa [h]
  · intro h
    exact ⟨fun _ => u false,rfl,h⟩

theorem graphs : term D F (graphPair F) ∧ term D F (graphPair (F ∘ Bool.not)) :=
  ⟨⟨1,_,pin_old D false,funext fun _ => (pin_test _ _ false).symm⟩,
   ⟨1,_,pin_old D true,funext fun _ => (pin_test _ _ true).symm⟩⟩

#print axioms conj
#print axioms drop
#print axioms direction
#print axioms graphs

end Graviterra.ScalarTerms
end

end ScalarTerms

section ScalarProjection

/-!
# Graviterra — evaluating normal forms by old diagram operations

One-coordinate existential projection gives projection past an arbitrary
finite block of coordinates. A test with any finite number of uses of two
operator graphs therefore lies in every diagram containing its parameters.
-/

noncomputable section
namespace Graviterra.ScalarTerms

open Set Function ScalarWitness
variable {I J V : Type} [AddCommGroup V] {n : ℕ}

def pop : I ⊕ Option J → Option (I ⊕ J)
  | .inl i => some (.inl i)
  | .inr none => none
  | .inr (some j) => some (.inr j)

omit [AddCommGroup V] in
lemma pop_apply (u : I → V) (v : J → V) (a : V) :
    plug (Sum.elim u v) a ∘ pop = Sum.elim u (plug v a) := by
  funext i
  rcases i with _|(_|_) <;> rfl

variable (D : Old V)

lemma Old.project [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)} (h : D.has P) :
    D.has {u | ∃ v, Sum.elim u v ∈ P} := by
  revert P
  refine Fintype.induction_empty_option
    (P := fun J [_] => ∀ {P : Set (I ⊕ J → V)}, D.has P → D.has {u | ∃ v, Sum.elim u v ∈ P})
    ?_ ?_ ?_ J
  · intro A B _ e ih P hp
    let _ := Fintype.ofEquiv B e.symm
    have hh := ih (D.pull (Sum.map id e.symm) hp)
    convert hh using 1
    ext u
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨v ∘ e,?_⟩
      have eq : Sum.elim u (v ∘ e) ∘ Sum.map id e.symm = Sum.elim u v := by
        funext i
        cases i <;> simp
      rwa [eq]
    · rintro ⟨w,hw⟩
      refine ⟨w ∘ e.symm,?_⟩
      have eq : Sum.elim u w ∘ Sum.map id e.symm = Sum.elim u (w ∘ e.symm) := by
        funext i
        cases i <;> rfl
      rwa [eq] at hw
  · intro P hp
    let f : I ⊕ PEmpty → I := Sum.elim id PEmpty.elim
    convert D.pull f hp using 1
    ext u
    simp only [mem_ofPred_eq]
    have eq (w : PEmpty → V) : Sum.elim u w = u ∘ f := by
      funext i
      rcases i with _|i
      · rfl
      exact i.elim
    exact ⟨fun ⟨w,hw⟩ => eq w ▸ hw, fun hu => ⟨0, by rw [eq]; exact hu⟩⟩
  · intro A _ ih P hp
    have hh := ih (D.drop (D.pull pop hp))
    convert hh using 1
    ext u
    simp only [mem_ofPred_eq, pop_apply]
    constructor
    · rintro ⟨w,hw⟩
      have eq : plug (w ∘ some) (w none) = w := by funext i; cases i <;> rfl
      exact ⟨w ∘ some,w none,by rwa [eq]⟩
    exact fun ⟨w,a,ha⟩ => ⟨_,ha⟩

lemma Old.all [Fintype I] [Fintype J] (P : J → Set (I → V)) (h : ∀ i, D.has (P i)) :
    D.has {u | ∀ i, u ∈ P i} := by
  classical
  have aux (s : Finset J) : D.has {u | ∀ i ∈ s, u ∈ P i} := by
    induction s using Finset.induction_on with
    | empty => simpa using D.full (I := I)
    | @insert i s _ ih =>
      have eq : {u | ∀ j ∈ insert i s, u ∈ P j} = P i ∩ {u | ∀ j ∈ s, u ∈ P j} := by
        ext
        simp
      rw [eq]
      exact D.cap (h i) ih
  simpa using aux Finset.univ

def graph (X : V → V) : Set (Bool → V) := {u | X (u false) = u true}

def testAt (X : V → V) (b : Bool) : Set (Sorts I n → V) :=
  {u | ∀ i, X (u (.inr (none,i))) = u (.inr (some b,i))}

lemma Old.test [Fintype I] {X : V → V} (hx : D.has (graph X)) (b : Bool) :
    D.has (testAt (I := I) (n := n) X b) := by
  let f (i : Fin n) : Bool → Sorts I n := fun j =>
    .inr (if j then some b else none,i)
  exact D.all (fun i => {u | u ∘ f i ∈ graph X}) (fun i => D.pull (f i) hx)

omit [AddCommGroup V] in
theorem see_eq (X Y : V → V) (P : Set (Sorts I n → V)) :
    see X Y P = {u | ∃ v, Sum.elim u v ∈ P ∩ (testAt X false ∩ testAt Y true)} := by
  ext u
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨triple X Y w,hw,fun _ => rfl,fun _ => rfl⟩
  rintro ⟨v,hv,hx,hy⟩
  let w := fun i => v (none,i)
  have eq : triple X Y w = v := by
    funext p
    rcases p with ⟨_|(_|_),i⟩
    · rfl
    · exact hx i
    · exact hy i
  exact ⟨w,by rwa [eq]⟩

theorem Old.observe [Fintype I] {P : Set (Sorts I n → V)} (hp : D.has P)
    {X Y : V → V} (hx : D.has (graph X)) (hy : D.has (graph Y)) :
    D.has (see X Y P) := by
  rw [see_eq]
  exact D.project (D.cap hp (D.cap (D.test hx false) (D.test hy true)))

#print axioms Old.project
#print axioms Old.observe
#print axioms see_eq

end Graviterra.ScalarTerms
end

end ScalarProjection

section ScalarFinite

/-!
# Graviterra — the unary test criterion for exchanging two operators

Rank equality is assumed only on the single family of unary observations
below. This constructs the common languages, both linear models, and the
actual conjugacy (an involution on two copies).
-/

noncomputable section
namespace Graviterra.ScalarTerms

open Set Function ScalarWitness ScalarMeets ScalarPairs ScalarExchange Cardinal
open scoped Cardinal

variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ} {n : ℕ}

/-- The ambient signature consists of additive labels in the given geometry. -/
structure Ambient (S : Space V κ) where
  alg : Old V
  label : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, alg.has P → S.G.label P
  zero : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, alg.has P → 0 ∈ P
  diff : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, alg.has P →
    ∀ {x y}, x ∈ P → y ∈ P → x - y ∈ P

variable (H : Ambient S) (D : Old V) (F : Bool → V → V)

def InAmbient : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → H.alg.has P

def read (P : Set (Unit → V)) : Set V := {v | (fun _ => v) ∈ P}

lemma read_unary {P : Set (Unit → V)} (h : H.alg.has P) : S.G.unary (read P) :=
  S.G.vertical (H.label (H.alg.pull (fun _ : Unit => (none : Option Empty)) h))

def value (S : Space V κ) (P : Set (Sorts Unit n → V)) (X Y : V → V) : ℝ :=
  S.G.r (read (see X Y P))

def SameRanks (S : Space V κ) (D : Old V) (F : Bool → V → V) : Prop :=
  ∀ {n : ℕ} {P : Set (Sorts Unit n → V)}, D.has P →
    value S P (F false) (F true) = value S P (F true) (F false)

structure Facts : Prop where
  old : InAmbient H D
  graphs : ∀ i, H.alg.has (graph (F i))
  same : SameRanks S D F

variable {H D F} (h : Facts H D F)

include h in
theorem present [Fintype I] {R : Pair V I} (hr : term D F R) (b : Bool) :
    H.alg.has (R b) := by
  obtain ⟨_,_,hp,rfl⟩ := hr
  exact H.alg.observe (h.old hp) (h.graphs b) (h.graphs _)

include h in
theorem rank {P : Bool → Set V} (hp : term D F (one P)) (b c : Bool) :
    S.G.r (P b) = S.G.r (P c) := by
  obtain ⟨n,R,hr,he⟩ := hp
  have eq (i : Bool) : P i = read (two F R i) := by
    rw [← he]
    rfl
  rw [eq b,eq c]
  cases b <;> cases c
  · rfl
  · exact h.same hr
  · exact (h.same hr).symm
  · rfl

def basis (h : Facts H D F) : Basis S where
  test P := term D F (one P)
  unary hp b := read_unary H (present h hp b)
  rank hp := rank h hp
  full := old D F D.full
  conj hp hq := ScalarTerms.conj D F hp hq

def paired (h : Facts H D F) : System S where
  basis := basis h
  term := term D F
  full := old D F D.full
  conj := fun hp hq => ScalarTerms.conj D F hp hq
  pull f := ScalarTerms.pull D F f
  drop := ScalarTerms.drop D F
  direction := ScalarTerms.direction D F
  label hp b := H.label (present h hp b)
  zero hp b := H.zero (present h hp b)
  diff hp b := H.diff (present h hp b)
  add := by
    intro I _ P hp b u v hu hv
    have ht := present h hp b
    simpa only [zero_sub, sub_neg_eq_add] using H.diff ht hu (H.diff ht (H.zero ht) hv)

variable (K : Type) [Field K] [Module K V]

structure WithLinear (D : Old V) (K : Type) [Field K] [Module K V] : Prop where
  scalar : ∀ k : K, D.has (graph (k • ·))
  sum : D.has {u : Option Bool → V | u (some false) + u (some true) = u none}

theorem lin (h : Facts H D F) (hK : WithLinear D K) : Linear (paired h) K :=
  ⟨fun a => old _ _ (hK.scalar a),old _ _ hK.sum⟩

/-- The conjugacy lives on the space itself and transports every finite
normal form in each arity to the reversed orientation. -/
theorem simultaneous (h : Facts H D F) (hK : WithLinear D K)
    (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V,
      (∀ b x, g (F b x) = F (!b) (g x)) ∧
      (∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
        ∀ v, v ∈ P ↔ g ∘ v ∈ P) ∧
      ∀ {I : Type} [Fintype I] {n : ℕ} {P : Set (Sorts I n → V)}, D.has P →
        ∀ v, v ∈ see (F false) (F true) P ↔ g ∘ v ∈ see (F true) (F false) P := by
  obtain ⟨g,hg⟩ := implement _ K (lin K h hK) hκ size
  refine ⟨g,?_,fun {_} [_] {_} hp => hg (old _ _ hp),?_⟩
  · intro b x
    cases b
    · exact ((hg (graphs D F).1 (ScalarLift.pair x (F false x))).mp rfl).symm
    exact ((hg (graphs D F).2 (ScalarLift.pair x (F true x))).mp rfl).symm
  intro I _ n P hp
  exact hg (P := two F P) ⟨n,P,hp,rfl⟩

/-- The order-two version, without any extra order hypothesis. -/
theorem involution (h : Facts H D F) (hK : WithLinear D K)
    (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : (V × V) ≃ₗ[K] (V × V), Involutive g ∧
      (∀ b x, g (double (F b) x) = double (F (!b)) (g x)) ∧
      ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
        ∀ v, onBoth P v ↔ onBoth P (g ∘ v) := by
  obtain ⟨g,he,hold,_⟩ := simultaneous K h hK hκ size
  exact ⟨swapWith g,twice g,fun b => transport g _ _ (he b) (by simp [he]),
    fun {_} [_] {P} hp => fixed g P (hold hp)⟩

#print axioms paired
#print axioms simultaneous
#print axioms involution

end Graviterra.ScalarTerms
end

end ScalarFinite

section ScalarTable

/-!
# Graviterra — rank-nullity for arbitrary labeled graphs

The primitive rank-nullity rule is for a projection. Applying it on the
graph in two different coordinate orders gives the rule for any map
whose graph is a label, restricted to any labeled domain.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J W : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S}

/-- Ordinary finite rank, arity symmetry, and the addition predicate. -/
structure Ranks (H : Ambient S) : Prop where
  add : H.alg.has {u : Option Bool → V | u (some false) + u (some true) = u none}
  empty : ∀ {I : Type} [Fintype I], S.G.d ({0} : Set (I → V)) = 0
  whole : ∀ {I : Type} [Fintype I], S.G.d (univ : Set (I → V)) = (Fintype.card I : ℝ)
  strict : ∀ {I : Type} [Fintype I] {P Q : Set (I → V)},
    H.alg.has P → H.alg.has Q → P ⊆ Q → P ≠ Q → S.G.d P < S.G.d Q
  one : ∀ {P : Set (Unit → V)}, H.alg.has P → S.G.d P = S.G.r (read P)
  flip : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)}, H.alg.has P →
    S.G.d P = S.G.d {u : J ⊕ I → V | u ∘ Sum.swap ∈ P}

def plot (f : (I → V) → (J → V)) : Set (I ⊕ J → V) :=
  {u | u ∘ Sum.inr = f (u ∘ Sum.inl)}

def onSet (f : (I → V) → (J → V)) (P : Set (I → V)) : Set (I ⊕ J → V) :=
  plot f ∩ {u | u ∘ Sum.inl ∈ P}

def part (f : (I → V) → (J → V)) (P : Set (I → V)) := {u ∈ P | f u = 0}

def rev (P : Set (I ⊕ J → V)) := {u : J ⊕ I → V | u ∘ Sum.swap ∈ P}

variable (T : Ranks H) (f : (I → V) → (J → V)) (P : Set (I → V))

omit [AddCommGroup V] in
lemma left_on : left (onSet f P) = P := by
  ext u
  exact ⟨fun ⟨_,h,e⟩ => e ▸ h.2,fun h => ⟨Sum.elim u (f u), ⟨rfl,h⟩,rfl⟩⟩

omit [AddCommGroup V] in
lemma left_rev : left (rev (onSet f P)) = f '' P := by
  ext u
  constructor
  · rintro ⟨v,⟨h,hp⟩,rfl⟩
    exact ⟨v ∘ Sum.inr,hp,h.symm⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨Sum.elim (f v) v,⟨rfl,hv⟩,rfl⟩

lemma ker_on (h : f 0 = 0) (hp : 0 ∈ P) :
    kernel (onSet f P) = {0} := by
  ext u
  change u = f 0 ∧ (0 : I → V) ∈ P ↔ u = 0
  simp only [h,hp,and_true]

lemma ker_rev : kernel (rev (onSet f P)) = part f P := by
  ext u
  change 0 = f u ∧ u ∈ P ↔ u ∈ P ∧ f u = 0
  rw [and_comm,eq_comm (a := f u)]

variable [Fintype I] [Fintype J] {f P}

lemma on_has (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    H.alg.has (onSet f P) :=
  H.alg.cap hf (H.alg.pull Sum.inl hp)

lemma part_has (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    H.alg.has (part f P) := by
  let s : I ⊕ J → Option I := Sum.elim some (fun _ => none)
  have he : part f P = P ∩ {u : I → V | plug u 0 ∘ s ∈ plot f} := by
    ext u
    change u ∈ P ∧ f u = 0 ↔ u ∈ P ∧ 0 = f u
    rw [eq_comm (a := f u)]
  rw [he]
  exact H.alg.cap hp (H.alg.sub s hf)

lemma left_has {Q : Set (I ⊕ J → V)} (h : H.alg.has Q) : H.alg.has (left Q) := by
  have e : left Q = {u | ∃ v, Sum.elim u v ∈ Q} := by
    ext u
    constructor
    · rintro ⟨w,hw,rfl⟩
      have eq : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
        funext i; cases i <;> rfl
      exact ⟨_,by rw [eq]; exact hw⟩
    exact fun ⟨v,hv⟩ => ⟨_,hv,rfl⟩
  rw [e]
  exact H.alg.project h

lemma image_has (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    H.alg.has (f '' P) := by
  rw [← left_rev]
  exact left_has (H := H) (H.alg.pull Sum.swap (on_has hf hp))

lemma map_zero (hf : H.alg.has (plot f)) : f 0 = 0 :=
  Eq.symm (show 0 = f 0 from H.zero hf)

include T

theorem nullity (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    S.G.d P = S.G.d (f '' P) + S.G.d (part f P) := by
  have h := on_has hf hp
  have h₁ := S.G.nullity (H.label h)
  have h₂ := S.G.nullity (H.label (show H.alg.has (rev (onSet f P)) from H.alg.pull Sum.swap h))
  rw [left_on, ker_on f P (map_zero hf) (H.zero hp), T.empty, add_zero] at h₁
  rw [left_rev, ker_rev] at h₂
  exact (h₁.symm.trans (T.flip h)).trans h₂

theorem image_eq [Fintype W] {g : (I → V) → (W → V)}
    (hf : H.alg.has (plot f)) (hg : H.alg.has (plot g)) (hp : H.alg.has P)
    (he : ∀ x ∈ P, f x = 0 ↔ g x = 0) :
    S.G.d (f '' P) = S.G.d (g '' P) := by
  have eq : part f P = part g P := by
    ext x
    exact and_congr_right (he x)
  have h := nullity T hf hp
  rw [eq,nullity T hg hp] at h
  exact (add_right_cancel h).symm

theorem mono {Q : Set (I → V)} (hp : H.alg.has P) (hq : H.alg.has Q) (h : P ⊆ Q) :
    S.G.d P ≤ S.G.d Q := by
  by_cases he : P = Q
  · rw [he]
  exact (T.strict hp hq h he).le

theorem bound (hp : H.alg.has P) : S.G.d P ≤ (Fintype.card I : ℝ) :=
  (mono T hp H.alg.full (subset_univ P)).trans_eq T.whole

theorem nonneg (hp : H.alg.has P) : 0 ≤ S.G.d P := by
  have bot : H.alg.has ({0} : Set (I → V)) := by
    have hh := H.alg.sub (fun b : Bool => if b then some () else none) H.alg.diag
    have eq : ({0} : Set (I → V)) = {u | ∀ i : I, 0 = u i} := by
      ext
      simp [funext_iff,eq_comm]
    rw [eq]
    exact H.alg.all (fun i => {u : I → V | 0 = u i})
      (fun i => H.alg.pull (fun _ : Unit => i) hh)
  exact (T.empty (I := I)).symm.trans_le (mono T bot hp (singleton_subset_iff.mpr (H.zero hp)))

#print axioms nullity
#print axioms image_eq
#print axioms bound
#print axioms nonneg

end Graviterra.ScalarTable
end

end ScalarTable

section ScalarArithmetic

/-!
# Graviterra — graph arithmetic and sums of distinguished predicates

All auxiliary coordinates are explicitly eliminated. This supplies closure
under the operations needed for specialization without a scalar extension.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J W : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} [Fintype I] [Fintype J] [Fintype W]

def select (f : J → I) : (I → V) →+ (J → V) where
  toFun u := u ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

def act (X : V →+ V) (J : Type) : (J → V) →+ (J → V) where
  toFun u := X ∘ u
  map_zero' := by ext; simp
  map_add' u v := by ext; simp

lemma map_has {X : V →+ V} (h : D.has (graph X)) (f : J → I) :
    D.has (plot ((act X J).comp (select f))) := by
  let index (j : J) (b : Bool) : I ⊕ J := if b then .inr j else .inl (f j)
  have e : plot ((act X J).comp (select f)) =
      {u | ∀ j : J, u ∘ index j ∈ ScalarTerms.graph X} := by
    ext u
    change u ∘ Sum.inr = X ∘ (u ∘ Sum.inl ∘ f) ↔ ∀ j : J, X (u (.inl (f j))) = u (.inr j)
    rw [eq_comm, funext_iff]
    rfl
  rw [e]
  exact D.all _ (fun i => D.pull (index i) h)

lemma select_has (D : Old V) (f : J → I) :
    D.has (plot (select f)) :=
  map_has (D := D) (X := AddMonoidHom.id V) D.diag f

lemma act_has {X : V →+ V} (h : D.has (graph X)) :
    D.has (plot (act X J)) :=
  map_has h id

variable (T : Ranks H)

include T in
lemma equal_sum (a b c : J → I) :
    H.alg.has {u : I → V | (u ∘ a) + (u ∘ b) = u ∘ c} := by
  let pos (j : J) : Option Bool → I := plug (fun i => if i then b j else a j) (c j)
  have he : {u : I → V | (u ∘ a) + (u ∘ b) = u ∘ c} =
      {u | ∀ j, u (a j) + u (b j) = u (c j)} := by
    ext
    simp only [mem_ofPred_eq, funext_iff, Pi.add_apply, comp_apply]
  rw [he]
  exact H.alg.all _ fun j => H.alg.pull (pos j) T.add

include T in
lemma minus_has {f g : (I → V) →+ (J → V)} (hf : H.alg.has (plot f))
    (hg : H.alg.has (plot g)) : H.alg.has (plot (f - g)) := by
  let a : J → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inl (.inr j)
  let b : J → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inr (.inr j)
  let c : J → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inr (.inl j)
  let i : I → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inl (.inl j)
  have h := H.alg.project (I := I ⊕ J) (J := J ⊕ J)
    (H.alg.cap (H.alg.pull (Sum.elim i c) hf)
      (H.alg.cap (H.alg.pull (Sum.elim i b) hg) (equal_sum T a b c)))
  convert h using 1
  ext u
  change u ∘ Sum.inr = f (u ∘ Sum.inl) - g (u ∘ Sum.inl) ↔
    ∃ v : J ⊕ J → V, v ∘ Sum.inl = f (u ∘ Sum.inl) ∧ v ∘ Sum.inr = g (u ∘ Sum.inl) ∧
      u ∘ Sum.inr + v ∘ Sum.inr = v ∘ Sum.inl
  rw [eq_sub_iff_add_eq]
  constructor
  · exact fun e => ⟨Sum.elim (f _) (g _),rfl,rfl,e⟩
  rintro ⟨v,h₁,h₂,h₃⟩
  rwa [h₁,h₂] at h₃

def plus (P Q : Set (I → V)) : Set (I → V) :=
  {w | ∃ x ∈ P, ∃ y ∈ Q, x + y = w}

include T in
lemma plus_has {P Q : Set (I → V)} (hp : H.alg.has P) (hq : H.alg.has Q) :
    H.alg.has (plus P Q) := by
  let x : I → I ⊕ (I ⊕ I) := fun i => .inr (.inl i)
  let y : I → I ⊕ (I ⊕ I) := fun i => .inr (.inr i)
  have h := H.alg.project (I := I) (J := I ⊕ I)
    (H.alg.cap (H.alg.pull x hp) (H.alg.cap (H.alg.pull y hq) (equal_sum T x y Sum.inl)))
  convert h using 1
  ext w
  change (∃ u ∈ P, ∃ v ∈ Q, u + v = w) ↔
    ∃ t : I ⊕ I → V, t ∘ Sum.inl ∈ P ∧ t ∘ Sum.inr ∈ Q ∧ t ∘ Sum.inl + t ∘ Sum.inr = w
  exact ⟨fun ⟨u,hu,v,hv,e⟩ => ⟨Sum.elim u v,hu,hv,e⟩,
    fun ⟨_,hu,hv,e⟩ => ⟨_,hu,_,hv,e⟩⟩

omit [Fintype I] [Fintype J] in
lemma plus_image (f : (I → V) →+ (J → V)) (P Q : Set (I → V)) :
    f '' (plus P Q) = plus (f '' P) (f '' Q) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,(map_add f u v).symm⟩
  rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨u+v,⟨u,hu,v,hv,rfl⟩,map_add f u v⟩

omit [Fintype I] in
lemma plus_mono {P Q P' Q' : Set (I → V)} (hp : P ⊆ P') (hq : Q ⊆ Q') :
    plus P Q ⊆ plus P' Q' :=
  fun _ ⟨x,hx,y,hy,e⟩ => ⟨x,hp hx,y,hq hy,e⟩

lemma bot_has (D : Old V) : D.has ({0} : Set (I → V)) := by
  have e : ({0} : Set (I → V)) = {u | ∀ i : I, 0 = u i} := by
    ext
    simp [funext_iff,eq_comm]
  rw [e]
  exact D.all _ (fun i => D.sub (fun b : Bool => if b then some i else none) D.diag)

#print axioms map_has
#print axioms minus_has
#print axioms plus_has
#print axioms plus_image

end Graviterra.ScalarTable
end

end ScalarArithmetic

section ScalarVariation

/-!
# Graviterra — specialization of commuting operators without a field extension

Let P be a labeled domain and let K a be the kernel there of the residual
equation at a. On K a, the other residuals each have the same image as the
input map J. We prove the total variation bound for these kernel ranks.
Neither existence of a generic point nor a field of endomorphisms is needed.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J]
  {P : Set (I → V)} {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}

structure Residual (H : Ambient S) (P : Set (I → V))
    (A : E → (I → V) →+ (J → V)) (B : (I → V) →+ (J → V)) : Prop where
  dom : H.alg.has P
  eqns : ∀ a, H.alg.has (plot (A a))
  head : H.alg.has (plot B)
  cross : ∀ a b, a ≠ b → A b '' part (A a) P = B '' part (A a) P

variable (T : Ranks H) (R : Residual H P A B)

omit [Fintype I] [Fintype J] in
lemma zero_map (L : (I → V) →+ (J → V)) : L '' ({0} : Set (I → V)) = {0} := by
  simp

omit [Fintype I] [Fintype J] in
lemma part_image (L : (I → V) →+ (J → V)) (P : Set (I → V)) :
    L '' part L P ⊆ {0} := by
  rintro _ ⟨_,h,rfl⟩
  exact h.2

omit [Fintype J] in
include R in
lemma residual_le (a b : E) : A b '' part (A a) P ⊆ B '' part (A a) P := by
  by_cases he : a = b
  · subst b
    apply (part_image _ P).trans
    exact singleton_subset_iff.mpr ⟨0,⟨H.zero R.dom,(A a).map_zero⟩,B.map_zero⟩
  exact (R.cross a b he).subset

include T R

/-- Build the sum of the kernels successively. Each new exceptional
kernel is charged only to the increase in rank of the input image. -/
theorem accumulate (s : Finset E) (c : E) :
    ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ P ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧
      (∀ b, A b '' W ⊆ B '' W) ∧
      (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part (A c) P))) ≤ S.G.d (B '' W) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero R.dom),
      fun _ _ => by rw [zero_map,zero_map],fun _ => by rw [zero_map,zero_map],?_⟩
    rw [Finset.sum_empty,zero_map,T.empty]
  | @insert a s hna ih =>
    obtain ⟨W,hw,hwP,out,inc,cost⟩ := ih
    let K := part (A a) P
    let L := plus W K
    have hk := part_has (R.eqns a) R.dom
    have hl : H.alg.has L := plus_has T hw hk
    have hlp : L ⊆ P := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      simpa only [zero_sub,sub_neg_eq_add] using
        H.diff R.dom (hwP hu) (H.diff R.dom (H.zero R.dom) hv.1)
    have sub (b) : A b '' L ⊆ B '' L := by
      unfold L
      rw [plus_image,plus_image]
      exact plus_mono (inc b) (residual_le R a b)
    refine ⟨L,hl,hlp,?_,sub,?_⟩
    · intro b hb
      rw [Finset.mem_insert,not_or] at hb
      unfold L K
      rw [plus_image, plus_image, out b hb.2, R.cross a b (Ne.symm hb.1)]
    have ker : part (A a) L = K := by
      refine Subset.antisymm (fun _ h => ⟨hlp h.1,h.2⟩) ?_
      intro v hv
      exact ⟨⟨0,H.zero hw,v,hv,zero_add _⟩,hv.2⟩
    have img : A a '' L = B '' W := by
      rw [← out a hna]
      apply Subset.antisymm
      · rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
        exact ⟨u,hu,by rw [map_add,hv.2,add_zero]⟩
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨u,hu,0,H.zero hk,add_zero _⟩,rfl⟩
    have h₁ := nullity T (R.eqns a) hl
    rw [ker,img] at h₁
    have h₂ := nullity T (R.eqns c) hl
    have h₃ := mono T (part_has (R.eqns c) hl) (part_has (R.eqns c) R.dom)
      (fun _ h => ⟨hlp h.1,h.2⟩)
    have h₄ := mono T (image_has (R.eqns c) hl) (image_has R.head hl) (sub c)
    rw [Finset.sum_insert hna]
    unfold K at h₁
    linarith only [h₁,h₂,h₃,h₄,cost]

theorem charge_sum (s : Finset E) (c : E) :
    (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part (A c) P))) ≤
      (Fintype.card J : ℝ) := by
  obtain ⟨W,hw,_,_,_,cost⟩ := accumulate T R s c
  exact cost.trans (bound T (image_has R.head hw))

omit T R in
def baseline (S : Space V κ) (A : E → (I → V) →+ (J → V)) (P : Set (I → V)) :=
  ⨅ a, S.G.d (part (A a) P)

theorem variation [Nonempty E] (s : Finset E) :
    (∑ a ∈ s, |S.G.d (part (A a) P) - baseline S A P|) ≤ (Fintype.card J : ℝ) := by
  have hl : BddBelow (range fun a => S.G.d (part (A a) P)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact nonneg T (part_has (R.eqns a) R.dom)
  have ge (a : E) : baseline S A P ≤ S.G.d (part (A a) P) :=
    ciInf_le hl a
  simp only [abs_of_nonneg (sub_nonneg.mpr (ge _)), Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  by_cases he : s.Nonempty
  · have pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
    rw [sub_le_comm,← div_le_iff₀' pos]
    apply le_ciInf
    intro c
    rw [div_le_iff₀' pos, sub_le_comm]
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] using charge_sum T R s c
  simp [Finset.not_nonempty_iff_eq_empty.mp he]

#print axioms accumulate
#print axioms charge_sum
#print axioms variation

end Graviterra.ScalarTable
end

end ScalarVariation

section ScalarSeparation

/-!
# Graviterra — from injective differences to uniform rank variation

On every fixed invariant domain, the variation estimate applies to a
family of commuting operators whose pairwise differences are injective.
We prove it for a projection of the kernel, so that existentially
quantified witnesses are allowed.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {P : Set (I → V)} {A : E → V →+ V}

structure Family (H : Ambient S) (A : E → V →+ V) : Prop where
  has : ∀ a, H.alg.has (ScalarTerms.graph (A a))
  commute : ∀ a b x, A a (A b x) = A b (A a x)
  sep : ∀ a b, a ≠ b → ∀ x, A a x = A b x → x = 0

def Stable (A : E → V →+ V) (P : Set (I → V)) : Prop :=
  ∀ a u, u ∈ P → A a ∘ u ∈ P

def residual (i o : J → I) (X : V →+ V) : (I → V) →+ (J → V) :=
  select o - (act X J).comp (select i)

lemma res_apply (i o : J → I) (X : V →+ V) (u : I → V) (j : J) :
    residual i o X u j = u (o j) - X (u (i j)) := rfl

lemma res_zero (i o : J → I) (X : V →+ V) (u : I → V) :
    residual i o X u = 0 ↔ ∀ j, u (o j) = X (u (i j)) := by
  simp only [funext_iff, res_apply, Pi.zero_apply, sub_eq_zero]

variable (T : Ranks H) (F : Family H A) [Fintype I] [Fintype J]

include T F in
lemma res_has (i o : J → I) (a : E) : H.alg.has (plot (residual i o (A a))) :=
  minus_has T (select_has H.alg o) (map_has (F.has a) i)

include T F in
theorem separated (i o : J → I) (hp : H.alg.has P) (stable : Stable A P) :
    Residual H P (fun a => residual i o (A a)) (select i) := by
  refine ⟨hp,res_has T F i o,select_has H.alg i,?_⟩
  intro a b hab
  let Q := part (residual i o (A a)) P
  have hq : H.alg.has Q := part_has (res_has T F i o a) hp
  have subset : residual i o (A b) '' Q ⊆ select i '' Q := by
    rintro _ ⟨u,hu,rfl⟩
    have eq := (res_zero _ _ _ _).mp hu.2
    refine ⟨A a ∘ u - A b ∘ u,⟨H.diff hp (stable a u hu.1) (stable b u hu.1),?_⟩,?_⟩
    · rw [res_zero]
      intro j
      simp only [Pi.sub_apply,comp_apply,eq,map_sub,F.commute b a]
    funext j
    change A a (u (i j)) - A b (u (i j)) = _
    rw [res_apply,eq]
  have eq := image_eq T (res_has T F i o b) (select_has H.alg i) hq (by
    intro u hu
    have he := (res_zero _ _ _ _).mp hu.2
    rw [res_zero]
    constructor
    · intro h
      exact funext fun j => F.sep a b hab _ ((he j).symm.trans (h j))
    intro hz j
    have hi : u (i j) = 0 := congrFun hz j
    rw [he,hi,(A a).map_zero,(A b).map_zero])
  by_contra ne
  exact (T.strict (image_has (res_has T F i o b) hq) (image_has (select_has H.alg i) hq)
    subset ne).ne eq

def seen (P : Set (I → V)) (i o : J → I) (q : I) (X : V →+ V) : Set (Unit → V) :=
  select (fun _ : Unit => q) '' part (residual i o X) P

include T F in
theorem projected [Nonempty E] (i o : J → I) (q : I) (hp : H.alg.has P)
    (stable : Stable A P) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.r (read (seen P i o q (A a))) - g|) ≤
        2 * (Fintype.card J : ℝ) := by
  let L := select (V := V) (fun _ : Unit => q)
  let R := fun a => residual i o (A a)
  let Q := part L P
  have hL : H.alg.has (plot L) := select_has H.alg _
  have hq : H.alg.has Q := part_has hL hp
  have sq : Stable A Q := by
    intro a u hu
    have he : u q = 0 := congrFun hu.2 ()
    refine ⟨stable a u hu.1,?_⟩
    ext j
    change A a (u q) = 0
    rw [he,(A a).map_zero]
  refine ⟨baseline S R P - baseline S R Q,?_⟩
  intro s
  have hs := variation T (separated T F i o hp stable) s
  have ht := variation T (separated T F i o hq sq) s
  rw [two_mul]
  refine le_trans ?_ (add_le_add hs ht)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hr := part_has (res_has T F i o a) hp
  have eq : part L (part (R a) P) = part (R a) Q := by
    ext u
    exact and_right_comm
  have hn := nullity T hL hr
  change S.G.d (part (R a) P) = S.G.d (seen P i o q (A a)) + S.G.d (part L (part (R a) P)) at hn
  have ho : H.alg.has (seen P i o q (A a)) := image_has hL hr
  rw [eq,T.one ho] at hn
  have herr :
      S.G.r (read (seen P i o q (A a))) - (baseline S R P - baseline S R Q) =
      (S.G.d (part (R a) P) - baseline S R P) - (S.G.d (part (R a) Q) - baseline S R Q) := by
    linarith only [hn]
  rw [herr]
  exact abs_sub _ _

#print axioms separated
#print axioms projected

end Graviterra.ScalarTable
end

end ScalarSeparation

section ScalarSpecialization

/-!
# Graviterra — applying the variation theorem to simultaneous graph tests

Each scalar can vary while the graph in the other position stays fixed.
A single family gives both estimates by reordering the output marks.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal
variable {V I E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {A : E → V →+ V} {n : ℕ}

def enter (i : Fin n) : Sorts Unit n := .inr (none,i)
def leave (b : Bool) (i : Fin n) : Sorts Unit n := .inr (some b,i)

omit [AddCommGroup V] in
lemma first_out (P : Set (Sorts Unit n → V)) (X Y : V → V) :
    see X Y P = (fun w => w ∘ Sum.inl) '' (P ∩ (testAt X false ∩ testAt Y true)) := by
  rw [see_eq]
  ext u
  constructor
  · exact fun ⟨v,hv⟩ => ⟨Sum.elim u v,hv,rfl⟩
  rintro ⟨w,hw,rfl⟩
  have e : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext i; cases i <;> rfl
  exact ⟨w ∘ Sum.inr,by rwa [e]⟩

lemma first_eq (P : Set (Sorts Unit n → V)) (X Y : V →+ V) :
    see X Y P = seen (P ∩ testAt Y true) enter (leave false) (.inl ()) X := by
  rw [first_out]
  have e : P ∩ (testAt X false ∩ testAt Y true) =
      part (residual enter (leave false) X) (P ∩ testAt Y true) := by
    ext u
    simp only [part, testAt, mem_inter_iff, mem_ofPred_eq, res_zero, enter, leave]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,fun i => (h.2.1 i).symm⟩,
      fun h => ⟨h.1.1,fun i => (h.2 i).symm,h.1.2⟩⟩
  rw [e]
  rfl

lemma second_eq (P : Set (Sorts Unit n → V)) (X Y : V →+ V) :
    see X Y P = seen (P ∩ testAt X false) enter (leave true) (.inl ()) Y := by
  rw [first_out]
  have e : P ∩ (testAt X false ∩ testAt Y true) =
      part (residual enter (leave true) Y) (P ∩ testAt X false) := by
    ext u
    simp only [part, testAt, mem_inter_iff, mem_ofPred_eq, res_zero, enter, leave]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun i => (h.2.2 i).symm⟩,
      fun h => ⟨h.1.1,h.1.2,fun i => (h.2 i).symm⟩⟩
  rw [e]
  rfl

lemma stable_inter {P : Set (Sorts I n → V)} (hp : Stable A P) {Y : V →+ V}
    (comm : ∀ a x, Y (A a x) = A a (Y x)) (b : Bool) : Stable A (P ∩ testAt Y b) := by
  intro a u hu
  exact ⟨hp a u hu.1,fun i => (comm _ _).trans (congrArg (A a) (hu.2 i))⟩

def Budget (r : E → ℝ) (n : ℕ) : Prop :=
  ∃ g : ℝ, ∀ s : Finset E, (∑ a ∈ s, |r a - g|) ≤ 2 * (n : ℝ)

theorem both [Nonempty E] (T : Ranks H) (F : Family H A)
    {P : Set (Sorts Unit n → V)} (hp : H.alg.has P) (hs : Stable A P)
    {Y : V →+ V} (hy : H.alg.has (ScalarTerms.graph Y))
    (comm : ∀ a x, Y (A a x) = A a (Y x)) :
    Budget (fun a => value S P (A a) Y) n ∧ Budget (fun a => value S P Y (A a)) n := by
  constructor
  · simpa only [Budget, value, first_eq, Fintype.card_fin] using
      projected T F enter (leave false) (.inl ()) (H.alg.cap hp (H.alg.test hy true))
        (stable_inter hs comm true)
  · simpa only [Budget, value, second_eq, Fintype.card_fin] using
      projected T F enter (leave true) (.inl ()) (H.alg.cap hp (H.alg.test hy false))
        (stable_inter hs comm false)

lemma Budget.sequence {r : E → ℝ} {g : ℝ}
    (bound : ∀ s : Finset E, (∑ a ∈ s, |r a - g|) ≤ 2 * (n : ℝ))
    (f : ℕ → E) (hf : Injective f) (m : ℕ) :
    (∑ a ∈ Finset.range m, |r (f a) - g|) ≤ 2 * (n : ℝ) := by
  classical
  simpa only [Finset.sum_image hf.injOn] using bound ((Finset.range m).image f)

theorem Budget.orbit {r : E → ℝ} (h : Budget r n)
    (f : ℕ → E) (hf : Injective f) {v : ℝ} (hv : ∀ i, r (f i) = v) :
    ∀ s : Finset E, (∑ a ∈ s, |r a - v|) ≤ 2 * (n : ℝ) := by
  obtain ⟨g,hg⟩ := h
  have e : v = g := by
    by_contra ne
    have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨m,hm⟩ := exists_nat_gt (2 * (n : ℝ) / |v - g|)
    have hh := Budget.sequence hg f hf m
    simp only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
    exact (not_lt_of_ge hh) ((div_lt_iff₀ pos).mp hm)
  exact e.symm ▸ hg

#print axioms both
#print axioms Budget.sequence
#print axioms Budget.orbit

end Graviterra.ScalarTable
end

end ScalarSpecialization

section ScalarTransport

/-!
# Graviterra — orbit ranks from an actual conjugator

An additive equivalence with a labeled graph that carries old predicates
into themselves preserves them setwise. Intertwining each operator in the
pair transports every observation and preserves its rank.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {n : ℕ}
  {L : V ≃+ V} {P : Set (I → V)}

def Preserves (D : Old V) (L : V → V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → ∀ v ∈ P, L ∘ v ∈ P

lemma act_hom (L : V ≃+ V) (I : Type) :
    Injective (act L.toAddMonoidHom I) := by
  intro u v h
  exact funext fun i => L.injective (congrFun h i)

theorem rank_act [Fintype I] (T : Ranks H) (hL : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) :
    S.G.d (act L.toAddMonoidHom I '' P) = S.G.d P := by
  have g := act_has (J := I) (X := L.toAddMonoidHom) hL
  have h := nullity T g hp
  have eq : part (act L.toAddMonoidHom I) P = {0} := by
    ext u
    exact ⟨fun hu => (act_hom L I) (hu.2.trans (act L.toAddMonoidHom I).map_zero.symm),
      fun he => (show u = 0 from he).symm ▸ (show (0 : I → V) ∈ part _ P from
        ⟨H.zero hp,(act L.toAddMonoidHom I).map_zero⟩)⟩
  rw [eq,T.empty,add_zero] at h
  exact h.symm

theorem stabilized [Fintype I] (T : Ranks H) (hL : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (h : ∀ v ∈ P, L ∘ v ∈ P) :
    act L.toAddMonoidHom I '' P = P := by
  by_contra ne
  have hh := image_has (act_has (J := I) (X := L.toAddMonoidHom) hL) hp
  exact (T.strict hh hp (image_subset_iff.mpr h) ne).ne (rank_act T hL hp)

lemma act_observation {X Y X' Y' : V →+ V} (R : Set (Sorts I n → V))
    (he : act L.toAddMonoidHom _ '' R = R)
    (hx : ∀ u, L (X u) = X' (L u)) (hy : ∀ u, L (Y u) = Y' (L u)) :
    act L.toAddMonoidHom I '' see X Y R = see X' Y' R := by
  have fixed (v) : v ∈ R ↔ L ∘ v ∈ R := by
    constructor
    · intro h
      exact (show act L.toAddMonoidHom _ '' R ⊆ R from he.subset) ⟨v,h,rfl⟩
    intro h
    obtain ⟨u,hu,heu⟩ := he.symm.subset h
    have equ : u = v := act_hom L _ heu
    exact equ ▸ hu
  have eq (u : I → V) (w : Fin n → V) : L ∘ Sum.elim u (triple X Y w) =
      Sum.elim (L ∘ u) (triple X' Y' (L ∘ w)) := by
    funext i
    rcases i with _|⟨_|(_|_),i⟩
    · rfl
    · rfl
    · exact hx _
    exact hy _
  ext v
  constructor
  · rintro ⟨u,⟨w,hw⟩,rfl⟩
    have h := (fixed _).mp hw
    rw [eq] at h
    exact ⟨_,h⟩
  rintro ⟨w,hw⟩
  have inv {J : Type} (u : J → V) : L ∘ (L.symm ∘ u) = u :=
    funext fun _ => L.apply_symm_apply _
  refine ⟨L.symm ∘ v,⟨L.symm ∘ w,?_⟩,inv v⟩
  rw [fixed,eq,inv,inv]
  exact hw

theorem transport (T : Ranks H) (hL : H.alg.has (ScalarTerms.graph L))
    {X Y X' Y' : V →+ V} {R : Set (Sorts Unit n → V)}
    (hr : H.alg.has R) (h : ∀ v ∈ R, L ∘ v ∈ R)
    (hX : H.alg.has (ScalarTerms.graph X)) (hY : H.alg.has (ScalarTerms.graph Y))
    (hx : ∀ u, L (X u) = X' (L u)) (hy : ∀ u, L (Y u) = Y' (L u)) :
    value S R X' Y' = value S R X Y := by
  have hp := H.alg.observe hr hX hY
  have eq := act_observation R (stabilized T hL hr h) hx hy
  unfold value
  rw [← eq,← T.one hp,← T.one (image_has (act_has (X := L.toAddMonoidHom) hL) hp)]
  exact rank_act T hL hp

#print axioms rank_act
#print axioms stabilized
#print axioms transport

end Graviterra.ScalarTable
end

end ScalarTransport
