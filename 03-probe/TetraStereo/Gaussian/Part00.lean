module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

section ScalarMatch

/-!
# Graviterra — ranked back-and-forth with uncountable test families

A partial match passes tests on every finite list of its pairs. A proposed
extension can fail at some finite parameter list with a positive deficit.
A finite sum bound for the deficits, separately at each parameter list,
gives the extension property. We obtain a total match by recursion on the
initial ordinal, without regularity assumptions on the cardinal.

The ranked geometric production of the candidates is a separate input.
-/

noncomputable section
namespace Graviterra.ScalarMatch

open Cardinal Function Set
open scoped Cardinal

variable {X Y I : Type} {κ : Cardinal}

/-- The number of parameters may approach κ. Each list excludes only
countably many proposals, even though the test family need not be countable. -/
theorem avoid {S : Type} (hκ : ℵ₀ < κ) (hs : #S < κ) (hi : #I = κ)
    (d : List S → I → ℝ) (hd : ∀ l, 0 ≤ d l)
    (budget : ∀ l, ∀ F : Finset I, ∑ i ∈ F, d l i ≤ (l.length : ℝ) + 1) :
    ∃ i, ∀ l, d l i = 0 := by
  let bad (l : List S) := Function.support (d l)
  have hc (l : List S) : #(bad l) ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr (summable_of_sum_le (hd l) (budget l)).countable_support
  have hlt : #(⋃ l, bad l) < κ :=
    (mk_iUnion_le bad).trans_lt (Cardinal.mul_lt_of_lt hκ.le
      ((mk_list_le_max S).trans_lt (max_lt hκ hs)) ((ciSup_le hc).trans_lt hκ))
  by_contra! h
  have hu : (⋃ l, bad l) = Set.univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨l, hl⟩ := h i
    exact mem_iUnion.mpr ⟨l, hl⟩
  rw [hu, mk_univ, hi] at hlt
  exact lt_irrefl _ hlt

variable (test : List (X × Y) → Prop)

def good (s : Set (X × Y)) : Prop :=
  ∀ l, (∀ v ∈ l, v ∈ s) → test l

def covers : X ⊕ Y → X × Y → Prop
  | .inl x, p => p.1 = x
  | .inr y, p => p.2 = y

structure Candidates (κ : Cardinal) : Prop where
  empty : test []
  size : #(X ⊕ Y) ≤ κ
  uncountable : ℵ₀ < κ
  propose : ∀ s : Set (X × Y), #s < κ → good test s → ∀ a : X ⊕ Y,
    ∃ (p : κ.ord.ToType → X × Y) (d : List s → κ.ord.ToType → ℝ),
      (∀ i, covers a (p i)) ∧ (∀ l, 0 ≤ d l) ∧
      (∀ l, ∀ F : Finset κ.ord.ToType, ∑ i ∈ F, d l i ≤ (l.length : ℝ) + 1) ∧
      ∀ i, (∀ l, d l i = 0) → good test (insert (p i) s)

theorem extend (H : Candidates test κ) (s : Set (X × Y)) (hs : #s < κ)
    (hg : good test s) (a : X ⊕ Y) :
    ∃ p, covers a p ∧ good test (insert p s) := by
  obtain ⟨p, d, hp, hd, hb, hg'⟩ := H.propose s hs hg a
  obtain ⟨i, hi⟩ := avoid H.uncountable hs (mk_ord_toType κ) d hd hb
  exact ⟨p i, hp i, hg' i hi⟩

/-- A finite nonempty list of positions in a well order has a last position. -/
lemma bounded_list {α β : Type} [LinearOrder α] (p : α → β)
    {s : Set α} (l : List β) (hl : ∀ v ∈ l, ∃ j ∈ s, p j = v) :
    l = [] ∨ ∃ i ∈ s, ∀ v ∈ l, ∃ j ≤ i, p j = v := by
  induction l with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    right
    obtain ⟨i, hi, he⟩ := hl v (List.mem_cons_self ..)
    rcases ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) with hz | ⟨k, hk, ht⟩
    · subst vs
      refine ⟨i, hi, ?_⟩
      intro w hw
      exact ⟨i, le_rfl, he.trans (List.mem_singleton.mp hw).symm⟩
    · refine ⟨max i k, ?_, ?_⟩
      · rcases le_total i k with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact ⟨i, le_max_left .., he⟩
      obtain ⟨j, hj, he'⟩ := ht w h
      exact ⟨j, hj.trans (le_max_right ..), he'⟩

def prev {α β : Type} [LinearOrder α] (p : α → β) (i : α) : Set β :=
  range fun j : Iio i => p j.val

lemma good_range {α : Type} [LinearOrder α] (p : α → X × Y)
    (z : test []) (s : Set α)
    (step : ∀ i ∈ s, good test (insert (p i) (prev p i))) :
    good test (p '' s) := by
  intro l h
  rcases bounded_list p (s := s) l h with hz | ⟨i, hi, hle⟩
  · exact hz.symm ▸ z
  apply step i hi
  intro v hv
  obtain ⟨j, hj, he⟩ := hle v hv
  rcases hj.eq_or_lt with hji | hji
  · subst j
    exact mem_insert_iff.mpr (Or.inl he.symm)
  exact mem_insert_of_mem _ ⟨⟨j, hji⟩, he⟩

/-- Requests on both sides are interleaved in a single initial ordinal. -/
theorem total [Nonempty X] [Nonempty Y] (H : Candidates test κ) :
    ∃ s : Set (X × Y), good test s ∧
      (∀ x, ∃ y, (x, y) ∈ s) ∧ (∀ y, ∃ x, (x, y) ∈ s) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (H.size.trans_eq (mk_ord_toType κ).symm)
  let req := Function.invFun e
  have sur : Surjective req := (leftInverse_invFun e.injective).surjective
  let pick (a : X ⊕ Y) (s : Set (X × Y)) : X × Y :=
    if h : #s < κ ∧ good test s then (extend test H s h.1 h.2 a).choose
    else Classical.arbitrary _
  let step (i : κ.ord.ToType) (f : ∀ j : κ.ord.ToType, j < i → X × Y) : X × Y :=
    pick (req i) (range fun j : Iio i => f j j.property)
  let p : κ.ord.ToType → X × Y :=
    wellFounded_lt.fix (C := fun _ => X × Y) step
  have recstep (i : κ.ord.ToType) :
      covers (req i) (p i) ∧ good test (insert (p i) (prev p i)) := by
    apply wellFounded_lt.induction i
    · intro i ih
      have hs : #(prev p i) < κ := mk_range_le.trans_lt (show #(Iio i) < κ by simpa using mk_Iio_lt i (by simp))
      have hg : good test (prev p i) := by
        have hprev : prev p i = p '' Iio i := by rw [image_eq_range]; rfl
        rw [hprev]
        exact good_range test p H.empty _ (fun j hj => (ih j (mem_Iio.mp hj)).2)
      have eq : p i = pick (req i) (prev p i) := by
        exact wellFounded_lt.fix_eq step i
      rw [eq]
      unfold pick
      rw [dite_eq_left (And.intro hs hg)]
      exact (extend test H _ hs hg _).choose_spec
  refine ⟨range p, ?_, ?_, ?_⟩
  · rw [← image_univ]
    exact good_range test p H.empty Set.univ (fun i _ => (recstep i).2)
  · intro x
    obtain ⟨i, hi⟩ := sur (.inl x)
    have h := (recstep i).1
    rw [hi] at h
    exact ⟨(p i).2, i, Prod.ext h rfl⟩
  · intro y
    obtain ⟨i, hi⟩ := sur (.inr y)
    have h := (recstep i).1
    rw [hi] at h
    exact ⟨(p i).1, i, Prod.ext rfl h⟩

variable {K : Type} [Field K] [AddCommGroup X] [AddCommGroup Y]
variable [Module K X] [Module K Y]

/-- Equality, addition and scalar multiplication are among the tests. -/
structure LinearTests (K : Type) [Field K] [Module K X] [Module K Y] : Prop where
  eqn : ∀ a b, test [a,b] → (a.1 = b.1 ↔ a.2 = b.2)
  add : ∀ a b c, test [a,b,c] → a.1 + b.1 = c.1 → a.2 + b.2 = c.2
  smul : ∀ (k : K) a b, test [a,b] → k • a.1 = b.1 → k • a.2 = b.2

theorem lift_match (H : Candidates test κ) (L : LinearTests test K) :
    ∃ g : X ≃ₗ[K] Y, good test (range fun x => (x, g x)) := by
  obtain ⟨s, hs, left, right⟩ := total test H
  choose f hf using left
  have hp (x x' : X) : test [(x,f x),(x',f x')] :=
    hs _ (by simp [hf])
  have inj : Injective f := fun x x' h => (L.eqn _ _ (hp x x')).2 h
  have onto : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := right y
    have h := hs [(x,f x),(x,y)] (by simp [hf, hx])
    exact ⟨x, (L.eqn _ _ h).1 rfl⟩
  let g : X ≃ₗ[K] Y :=
    { Equiv.ofBijective f ⟨inj, onto⟩ with
      map_add' := fun x z =>
        (L.add (x,f x) (z,f z) (x+z,f (x+z)) (hs _ (by simp [hf])) rfl).symm
      map_smul' := fun k x =>
        (L.smul k (x,f x) (k • x, f (k • x)) (hp _ _) rfl).symm }
  refine ⟨g, ?_⟩
  intro l hl
  apply hs
  intro v hv
  obtain ⟨x, rfl⟩ := hl v hv
  exact hf x

theorem simultaneous {J : Type} (H : Candidates test κ) (L : LinearTests test K)
    (A : J → X → X) (B : J → Y → Y)
    (graph : ∀ (j : J) a b, test [a,b] → A j a.1 = b.1 → B j a.2 = b.2) :
    ∃ g : X ≃ₗ[K] Y, good test (range fun x => (x, g x)) ∧
      ∀ j x, g (A j x) = B j (g x) := by
  obtain ⟨g, hg⟩ := lift_match test H L
  refine ⟨g, hg, fun j x => ?_⟩
  exact (graph j (x,g x) (A j x, g (A j x))
    (hg _ (by simp [Set.mem_range])) rfl).symm

#print axioms avoid
#print axioms extend
#print axioms total
#print axioms lift_match
#print axioms simultaneous

end Graviterra.ScalarMatch

end
end ScalarMatch

section ScalarWitness

/-!
# Graviterra — the geometric budget in the lifting theorem

We work with predicates on finite lists of vectors, with one coordinate
distinguished by Option.none. A test on any number of candidate vectors can
share one tuple of parameters and one origin. Rank-nullity charges all the
positive vertical deficits to those shared coordinates, exactly once.

All rank requirements are local to the indicated distinguished predicates.
No rank-nullity is required of arbitrary subspaces of the vector model.
-/

noncomputable section
namespace Graviterra.ScalarWitness

open Set Function Cardinal
open scoped Cardinal

variable {I J V : Type} {κ : Cardinal.{0}}

/-- Adjoin a common last coordinate to the parameter list. -/
def plug (u : I → V) (t : V) : Option I → V
  | none => t
  | some i => u i

/-- Product of unary predicates, indexed by arbitrary finite coordinates. -/
def box (K : J → Set V) : Set (J → V) := {v | ∀ j, v j ∈ K j}

variable [AddCommGroup V]

def vert (P : Set (Option I → V)) : Set V := {v | plug 0 v ∈ P}

/-- The first block contains the common parameters and the origin b.
The second contains the independently chosen displacements t_j. -/
def probe (K : Set V) (Q : J → Set (Option I → V)) : Set (Option I ⊕ J → V) :=
  {z | ∀ j, z (.inr j) ∈ K ∧
    plug (fun i => z (.inl (some i))) (z (.inl none) + z (.inr j)) ∈ Q j}

def left (P : Set (I ⊕ J → V)) : Set (I → V) :=
  (fun z => z ∘ Sum.inl) '' P

def right (P : Set (I ⊕ J → V)) : Set (J → V) :=
  (fun z => z ∘ Sum.inr) '' P

def kernel (P : Set (I ⊕ J → V)) : Set (J → V) :=
  {v | Sum.elim (0 : I → V) v ∈ P}

theorem exact_kernel (K : Set V) (Q : J → Set (Option I → V)) :
    kernel (probe K Q) = box (fun j => K ∩ vert (Q j)) := by
  ext v
  simp [kernel, probe, box, vert, Set.mem_inter_iff]
  rfl

/-- Unary and finite-arity distinguished spaces, normalized ranks and
independent readouts. Products and projections only involve finite sorts. -/
structure Geometry (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  unary : Set V → Prop
  label : {I : Type} → Set (I → V) → Prop
  r : Set V → ℝ
  d : {I : Type} → Set (I → V) → ℝ
  strict : ∀ {K L}, unary K → unary L → K ⊆ L → K ≠ L → r K < r L
  meet : ∀ {K L}, unary K → unary L → unary (K ∩ L)
  infs : ∀ (A : Set (Set V)), (∀ L ∈ A, unary L) → unary (⋂₀ A)
  full : ∀ {I : Type} [Fintype I], label (univ : Set (I → V))
  vertical : ∀ {I : Type} [Fintype I] {P : Set (Option I → V)}, label P → unary (vert P)
  probe_ok : ∀ {I J : Type} [Fintype I] [Fintype J] {K : Set V}
    {Q : J → Set (Option I → V)}, unary K → (∀ j, label (Q j)) → label (probe K Q)
  projection : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → label (right P)
  product : ∀ {J : Type} [Fintype J] (K : J → Set V), (∀ j, unary (K j)) →
    d (box K) = ∑ j, r (K j)
  nullity : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → d P = d (left P) + d (kernel P)
  mass : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → d (left P) ≤ (Fintype.card I : ℝ)
  contract : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → d (right P) ≤ d P
  rich : ∀ {K}, unary K → ∃ v : κ.ord.ToType → V, (∀ i, v i ∈ K) ∧
    ∀ {J : Type} [Fintype J] (f : J → κ.ord.ToType), Injective f →
      ∀ {P : Set (J → V)}, label P → v ∘ f ∈ P → box (fun _ : J => K) ⊆ P

variable (G : Geometry V κ) {K : Set V} {v : κ.ord.ToType → V}

def Reads (G : Geometry V κ) (K : Set V) (v : κ.ord.ToType → V) : Prop :=
  (∀ i, v i ∈ K) ∧ ∀ {J : Type} [Fintype J] (f : J → κ.ord.ToType), Injective f →
    ∀ {P : Set (J → V)}, G.label P → v ∘ f ∈ P → box (fun _ : J => K) ⊆ P

theorem full_image [Fintype I] [Fintype J] (hK : G.unary K) (hv : Reads G K v)
    (f : J → κ.ord.ToType) (hf : Injective f) (Q : J → Set (Option I → V))
    (hq : ∀ j, G.label (Q j)) (u : I → V) (b : V)
    (hh : ∀ j, plug u (b + v (f j)) ∈ Q j) :
    right (probe K Q) = box (fun _ : J => K) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact fun j => (hz j).1
  · apply hv.2 f hf (G.projection (G.probe_ok hK hq))
    refine ⟨Sum.elim (plug u b) (v ∘ f), ?_, rfl⟩
    exact fun j => ⟨hv.1 _, hh j⟩

theorem budget [Fintype I] [Fintype J] (hK : G.unary K) (hv : Reads G K v)
    (f : J → κ.ord.ToType) (hf : Injective f) (Q : J → Set (Option I → V))
    (hq : ∀ j, G.label (Q j)) (u : I → V) (b : V)
    (hh : ∀ j, plug u (b + v (f j)) ∈ Q j) :
    ∑ j, (G.r K - G.r (K ∩ vert (Q j))) ≤ (Fintype.card I : ℝ) + 1 := by
  have hp := G.probe_ok hK hq
  have h := (G.contract hp).trans_eq (G.nullity hp)
  rw [full_image G hK hv f hf Q hq u b hh, exact_kernel, G.product _ (fun _ => hK),
      G.product _ (fun j => G.meet hK (G.vertical (hq j)))] at h
  have hm := G.mass hp
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hm
  rw [Finset.sum_sub_distrib]
  linarith only [h, hm]

/-- With an unbounded family of possible failures, select a single
witness per index. At a valid position use the full label at cost zero. -/
theorem charge [Fintype I] (hK : G.unary K) (hv : Reads G K v)
    (u : I → V) (b : V) (pass : κ.ord.ToType → Prop)
    (reject : ∀ i, ¬pass i → ∃ Q : Set (Option I → V),
      G.label Q ∧ plug u (b + v i) ∈ Q ∧ ¬ K ⊆ vert Q) :
    ∃ d : κ.ord.ToType → ℝ, (0 ≤ d) ∧ (∀ i, d i = 0 → pass i) ∧
      ∀ s : Finset κ.ord.ToType, ∑ i ∈ s, d i ≤ (Fintype.card I : ℝ) + 1 := by
  classical
  have exists_q (i : κ.ord.ToType) : ∃ Q : Set (Option I → V),
      G.label Q ∧ plug u (b + v i) ∈ Q ∧ (¬pass i → ¬ K ⊆ vert Q) := by
    by_cases h : pass i
    · exact ⟨univ, G.full, mem_univ _, fun h' => (h' h).elim⟩
    obtain ⟨Q,hq,hv',hn⟩ := reject i h
    exact ⟨Q,hq,hv',fun _ => hn⟩
  choose Q hq hm hn using exists_q
  let d := fun i => G.r K - G.r (K ∩ vert (Q i))
  have pos (i) (hne : K ∩ vert (Q i) ≠ K) : 0 < d i :=
    sub_pos.mpr (G.strict (G.meet hK (G.vertical (hq i))) hK inter_subset_left hne)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    by_cases h : K ∩ vert (Q i) = K
    · simp [d, h]
    exact (pos i h).le
  · intro i hi
    by_contra h
    apply (pos i _).ne' hi
    intro he
    exact hn i h (he ▸ inter_subset_right)
  intro s
  have h := budget (J := ↥s) (I := I) G hK hv (fun i : s => i.val) Subtype.val_injective
    (fun i : s => Q i.val) (fun i : s => hq i.val) u b (fun i : s => hm i.val)
  rw [← Finset.sum_attach s d]
  exact h

#print axioms charge
#print axioms exact_kernel
#print axioms full_image
#print axioms budget

end Graviterra.ScalarWitness

end
end ScalarWitness

section ScalarFibres

/-!
# Graviterra — transfer of cosets and the cost of violating a negative test

The language only needs conjunction, renaming coordinates, existential
projection and the order and meets of unary directions. Two interpretations
may have different ranks. No bound on the number of tests occurs.
-/

noncomputable section
namespace Graviterra.ScalarFibres

open Set Function Cardinal Graviterra.ScalarWitness
open scoped Cardinal

variable {κ : Cardinal.{0}} {I J S X Y : Type}

/-- A common language for the two representations. -/
structure Language where
  Pred : Type → Type
  Unary : Type
  order : Unary → Unary → Prop
  infs : Set Unary → Unary
  direction : ∀ {I : Type}, Pred (Option I) → Unary
  full : ∀ {I : Type}, Pred I
  both : ∀ {I : Type}, Pred I → Pred I → Pred I
  pull : ∀ {I J : Type}, (I → J) → Pred I → Pred J
  drop : ∀ {I : Type}, Pred (Option I) → Pred I

/-- Compactness for a downward directed family of nonempty cosets.
The requirement on directions spells out what is meant by a coset. -/
def CosetCompact {V : Type} [AddCommGroup V] {U : Type} (sub : U → Set V) : Prop :=
  ∀ {A : Type} [Nonempty A] (F : A → Set V), (∀ i, (F i).Nonempty) →
    (∀ i, ∃ L, ∀ a ∈ F i, ∀ b, b ∈ F i ↔ b - a ∈ sub L) →
    (∀ i j, ∃ k, F k ⊆ F i ∩ F j) → ∃ v, ∀ i, v ∈ F i

structure Model (D : Language) (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  G : Geometry V κ
  sub : D.Unary → Set V
  ev : ∀ {I : Type}, D.Pred I → Set (I → V)
  ordered : ∀ L K, D.order L K ↔ sub L ⊆ sub K
  meets : ∀ A v, v ∈ sub (D.infs A) ↔ ∀ L ∈ A, v ∈ sub L
  unary : ∀ L, G.unary (sub L)
  label : ∀ {I : Type} [Fintype I] (P : D.Pred I), G.label (ev P)
  zero : ∀ {I : Type} [Fintype I] (P : D.Pred I), 0 ∈ ev P
  add : ∀ {I : Type} [Fintype I] (P : D.Pred I) {u v}, u ∈ ev P → v ∈ ev P → u + v ∈ ev P
  diff : ∀ {I : Type} [Fintype I] (P : D.Pred I) {u v}, u ∈ ev P → v ∈ ev P → u - v ∈ ev P
  direction : ∀ {I : Type} [Fintype I] (P : D.Pred (Option I)), sub (D.direction P) = vert (ev P)
  full : ∀ {I : Type} [Fintype I], ev (D.full (I := I)) = Set.univ
  both : ∀ {I : Type} [Fintype I] (P Q : D.Pred I), ev (D.both P Q) = ev P ∩ ev Q
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → J) (P : D.Pred I) (u : J → V),
    u ∈ ev (D.pull f P) ↔ u ∘ f ∈ ev P
  drop : ∀ {I : Type} [Fintype I] (P : D.Pred (Option I)) (u : I → V),
    u ∈ ev (D.drop P) ↔ ∃ v, plug u v ∈ ev P
  compact : CosetCompact sub

variable {D : Language} [AddCommGroup X] [AddCommGroup Y]

/-- A constraint mentions finitely many arbitrary old symbols and one new vector. -/
structure Constraint (D : Language) (S : Type) where
  t : Finset S
  P : D.Pred (Option ↥t)

variable (M : Model D X κ) (N : Model D Y κ) (x : S → X) (y : S → Y)

def Same : Prop := ∀ (t : Finset S) (P : D.Pred ↥t),
  (fun i : t => x i) ∈ M.ev P ↔ (fun i : t => y i) ∈ N.ev P

theorem Same.symm (h : Same M N x y) : Same N M y x :=
  fun t P => (h t P).symm

def fibre (c : Constraint D S) : Set X :=
  {v | plug (fun i : c.t => x i) v ∈ M.ev c.P}

theorem fibre_coset (c : Constraint D S) (a : X) (ha : a ∈ fibre M x c) (b : X) :
    b ∈ fibre M x c ↔ b - a ∈ M.sub (D.direction c.P) := by
  rw [M.direction]
  let u := fun i : c.t => x i
  change plug u b ∈ M.ev c.P ↔ plug 0 (b - a) ∈ M.ev c.P
  have h : plug 0 (b - a) = plug u b - plug u a := by
    funext i
    cases i <;> simp [plug]
  rw [h]
  change plug u a ∈ M.ev c.P at ha
  constructor
  · exact fun hb => M.diff _ hb ha
  · intro hb
    simpa only [sub_add_cancel] using M.add c.P hb ha

namespace Constraint

def wide : Constraint D S := ⟨∅, D.full⟩

def enlarge {t : Finset S} (c : Constraint D S) (h : c.t ⊆ t) : D.Pred (Option ↥t) :=
  D.pull (Option.map fun i : c.t => (⟨i.val, h i.property⟩ : t)) c.P

theorem enlarge_iff {t : Finset S} (c : Constraint D S) (h : c.t ⊆ t) (v : X) :
    plug (fun i : t => x i) v ∈ M.ev (c.enlarge h) ↔ v ∈ fibre M x c := by
  unfold enlarge
  rw [M.pull]
  have he : plug (fun i : t => x i) v ∘
      Option.map (fun i : c.t => (⟨i.val, h i.property⟩ : t)) = plug (fun i : c.t => x i) v := by
    funext i
    cases i <;> rfl
  rw [he]
  rfl

open scoped Classical in
def conj (c e : Constraint D S) : Constraint D S :=
  ⟨c.t ∪ e.t, D.both (c.enlarge Finset.subset_union_left) (e.enlarge Finset.subset_union_right)⟩

theorem conj_iff (c e : Constraint D S) (v : X) :
    v ∈ fibre M x (c.conj e) ↔ v ∈ fibre M x c ∧ v ∈ fibre M x e := by
  unfold fibre conj
  simp only [mem_ofPred_eq, M.both, mem_inter_iff]
  exact and_congr (enlarge_iff M x _ _ _) (enlarge_iff M x _ _ _)

end Constraint

variable {M N x y}

theorem positives (h : Same M N x y) (a : X) :
    ∃ b, ∀ c, a ∈ fibre M x c → b ∈ fibre N y c := by
  let R := {c : Constraint D S // a ∈ fibre M x c}
  have hw : a ∈ fibre M x Constraint.wide := by
    simp [fibre, Constraint.wide, M.full]
    exact Set.mem_univ _
  let : Nonempty R := ⟨⟨Constraint.wide, hw⟩⟩
  have feas (i : R) : (fibre N y i.val).Nonempty :=
    (N.drop i.val.P _).mp ((h _ (D.drop i.val.P)).mp ((M.drop i.val.P _).mpr ⟨a,i.property⟩))
  have cos (i : R) : ∃ L, ∀ b ∈ fibre N y i.val, ∀ v, v ∈ fibre N y i.val ↔ v - b ∈ N.sub L :=
    ⟨D.direction i.val.P, fibre_coset N y i.val⟩
  have directed (i j : R) : ∃ k : R, fibre N y k.val ⊆ fibre N y i.val ∩ fibre N y j.val :=
    ⟨⟨i.val.conj j.val, (Constraint.conj_iff M x _ _ _).mpr ⟨i.property,j.property⟩⟩,
      fun _ hv => (Constraint.conj_iff N y _ _ _).mp hv⟩
  obtain ⟨b,hb⟩ := N.compact (fun i : R => fibre N y i.val) feas cos directed
  exact ⟨b,fun c hc => hb ⟨c,hc⟩⟩

def directions (M : Model D X κ) (x : S → X) (a : X) : D.Unary :=
  D.infs {L | ∃ c, a ∈ fibre M x c ∧ L = D.direction c.P}

theorem preserves {a : X} {b : Y} (hb : ∀ c, a ∈ fibre M x c → b ∈ fibre N y c)
    {t : Y} (ht : t ∈ N.sub (directions M x a)) :
    ∀ c, a ∈ fibre M x c → b + t ∈ fibre N y c := by
  intro c hc
  apply (fibre_coset N y c b (hb c hc) _).mpr
  rw [add_sub_cancel_left]
  exact (N.meets _ t).mp ht _ ⟨c,hc,rfl⟩

/-- If a new membership appears, find a reverse witness with that
membership and all the former positive memberships. Its difference
with the true source vector witnesses a strict loss of direction. -/
theorem deficit (h : Same M N x y) {a : X} {b : Y}
    (hb : ∀ c, a ∈ fibre M x c → b ∈ fibre N y c)
    (c : Constraint D S) (hn : a ∉ fibre M x c) (hy : b ∈ fibre N y c) :
    ¬ N.sub (directions M x a) ⊆ vert (N.ev c.P) := by
  intro hle
  rw [← N.direction, ← N.ordered] at hle
  obtain ⟨w, hw⟩ := positives (Same.symm M N x y h) b
  have ha : a - w ∈ M.sub (directions M x a) := by
    apply (M.meets _ _).mpr
    rintro _ ⟨e,he,rfl⟩
    exact (fibre_coset M x e w (hw e (hb e he)) a).mp he
  exact hn ((fibre_coset M x c w (hw c hy) a).mpr ((M.ordered _ _).mp hle ha))

/-- Produce a family covering a prescribed source vector, with a bounded
nonnegative charge on each finite parameter list. -/
theorem propose (h : Same M N x y) (a : X) :
    ∃ (p : κ.ord.ToType → Y) (d : List S → κ.ord.ToType → ℝ),
      (∀ l, 0 ≤ d l) ∧
      (∀ l, ∀ F : Finset κ.ord.ToType, ∑ i ∈ F, d l i ≤ (l.length : ℝ) + 1) ∧
      ∀ i, (∀ l, d l i = 0) → ∀ c, (a ∈ fibre M x c ↔ p i ∈ fibre N y c) := by
  classical
  obtain ⟨b,hb⟩ := positives h a
  let K := N.sub (directions M x a)
  have hK : N.G.unary K := N.unary _
  obtain ⟨v, hv, ht⟩ := N.G.rich hK
  have hr : Reads N.G K v := ⟨hv, ht⟩
  let p := fun i => b + v i
  have good (i) (c) : a ∈ fibre M x c → p i ∈ fibre N y c := preserves hb (hv i) c
  let pass (t : Finset S) (i : κ.ord.ToType) :=
    ∀ P : D.Pred (Option ↥t), p i ∈ fibre N y ⟨t,P⟩ → a ∈ fibre M x ⟨t,P⟩
  have charges (t : Finset S) :
      ∃ d : κ.ord.ToType → ℝ, (0 ≤ d) ∧ (∀ i, d i = 0 → pass t i) ∧
        ∀ F : Finset κ.ord.ToType, ∑ i ∈ F, d i ≤ (Fintype.card ↥t : ℝ) + 1 := by
    apply charge N.G hK hr (fun j : t => y j) b (pass t)
    intro i hi
    unfold pass at hi
    push Not at hi
    obtain ⟨P,hy,hn⟩ := hi
    exact ⟨N.ev P, N.label P, hy, deficit h (good i) ⟨t,P⟩ hn hy⟩
  choose d hd hpass hsum using charges
  refine ⟨p,fun l => d l.toFinset,fun l => hd _,?_,?_⟩
  · intro l F
    apply (hsum l.toFinset F).trans
    apply add_le_add_left
    rw [Fintype.card_coe]
    exact Nat.cast_le.mpr (List.toFinset_card_le l)
  · intro i hi c
    have hz : d c.t i = 0 := by simpa using hi c.t.toList
    exact ⟨good i c,hpass c.t i hz c.P⟩

#print axioms deficit
#print axioms propose
#print axioms fibre_coset
#print axioms positives

end Graviterra.ScalarFibres

end
end ScalarFibres

section ScalarMeets

/-!
# Graviterra — equal finite ranks determine the order of all unary meets

For an interpretation on each of two sides we assume equality of rank
only on a family closed under finite conjunction. The family of predicates
need not be countable. The missing infinitary comparison in the lifting
argument follows from continuity of unary ranks at intersections.
-/

noncomputable section
namespace Graviterra.ScalarMeets

open Set Cardinal ScalarWitness ScalarFibres

variable {V : Type} [AddCommGroup V] {κ : Cardinal.{0}}

/-- Continuity from above expressed without choosing a cofinal sequence. -/
def InfBound (G : Geometry V κ) : Prop :=
  ∀ {ι : Type} (P : ι → Set V), (∀ i, G.unary (P i)) → ∀ b : ℝ,
    (∀ s : Finset ι, b ≤ G.r {v | ∀ i ∈ s, v ∈ P i}) → b ≤ G.r {v | ∀ i, v ∈ P i}

structure Space (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  G : Geometry V κ
  infBound : InfBound G
  compact : CosetCompact (fun L : {L : Set V // G.unary L} => L.val)

variable (S : Space V κ)

structure Basis where
  test : (Bool → Set V) → Prop
  unary : ∀ {P}, test P → ∀ b, S.G.unary (P b)
  rank : ∀ {P}, test P → ∀ b c, S.G.r (P b) = S.G.r (P c)
  full : test (fun _ => univ)
  conj : ∀ {P Q}, test P → test Q → test (fun b => P b ∩ Q b)

lemma mono {P Q : Set V} (hp : S.G.unary P) (hq : S.G.unary Q) (h : P ⊆ Q) :
    S.G.r P ≤ S.G.r Q := by
  by_cases he : P = Q
  · rw [he]
  exact (S.G.strict hp hq h he).le

lemma all_unary {ι : Type} (P : ι → Set V) (h : ∀ i, S.G.unary (P i)) :
    S.G.unary {v | ∀ i, v ∈ P i} := by
  have he : {v | ∀ i, v ∈ P i} = ⋂₀ range P := by ext; simp
  rw [he]
  exact S.G.infs _ (by rintro _ ⟨i,rfl⟩; exact h i)

variable {S} (B : Basis S)

def Atom := {P : Bool → Set V // B.test P}

def atSide (b : Bool) (A : Set (Atom B)) : Set V :=
  {v | ∀ P : A, v ∈ P.val.val b}

lemma at_unary (b : Bool) (A : Set (Atom B)) : S.G.unary (atSide B b A) :=
  all_unary S (fun P : A => P.val.val b) fun P => B.unary P.val.property b

lemma atom_test {ι : Type} (P : ι → Atom B) (s : Finset ι) :
    B.test (fun b => {v | ∀ i ∈ s, v ∈ (P i).val b}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.full
  | @insert i s _ ih =>
    have he : (fun b => {v | ∀ j ∈ insert i s, v ∈ (P j).val b}) =
        fun b => (P i).val b ∩ {v | ∀ j ∈ s, v ∈ (P j).val b} := by
      ext b v
      simp
    rw [he]
    exact B.conj (P i).property ih

theorem meet_le (A : Set (Atom B)) (b c : Bool) :
    S.G.r (atSide B b A) ≤ S.G.r (atSide B c A) := by
  refine S.infBound (fun P : A => P.val.val c) (fun P => B.unary P.val.property c) _ ?_
  intro s
  have h := atom_test B (fun P : A => P.val) s
  exact (mono S (at_unary B b A) (B.unary h b) (fun _ hv i _ => hv i)).trans_eq
    (B.rank h b c)

theorem meet_rank (A : Set (Atom B)) (b c : Bool) :
    S.G.r (atSide B b A) = S.G.r (atSide B c A) :=
  le_antisymm (meet_le B A b c) (meet_le B A c b)

lemma union_side (b : Bool) (A D : Set (Atom B)) :
    atSide B b (A ∪ D) = atSide B b A ∩ atSide B b D := by
  ext v
  simp only [atSide, mem_ofPred_eq, mem_inter_iff, Subtype.forall, mem_union]
  grind

theorem ordered (A D : Set (Atom B)) (b c : Bool) :
    atSide B b A ⊆ atSide B b D ↔ atSide B c A ⊆ atSide B c D := by
  have iffRank (i : Bool) :
      atSide B i A ⊆ atSide B i D ↔ S.G.r (atSide B i (A ∪ D)) = S.G.r (atSide B i A) := by
    rw [union_side]
    constructor
    · intro h
      rw [inter_eq_self_of_subset_left h]
    intro h
    have ha := at_unary B i A
    have he : atSide B i A ∩ atSide B i D = atSide B i A := by
      by_contra ne
      exact (S.G.strict (S.G.meet ha (at_unary B i D)) ha inter_subset_left ne).ne h
    exact fun v hv => (show v ∈ atSide B i A ∩ atSide B i D from he.symm ▸ hv).2
  rw [iffRank, iffRank, meet_rank B (A ∪ D) b c, meet_rank B A b c]

lemma meet_side (b : Bool) (A : Set (Set (Atom B))) (v : V) :
    v ∈ atSide B b (⋃₀ A) ↔ ∀ L ∈ A, v ∈ atSide B b L := by
  simp only [atSide, mem_ofPred_eq, Subtype.forall, mem_sUnion]
  grind

def named (P : Bool → Set V) : Set (Atom B) := {a | a.val = P}

lemma named_side {P : Bool → Set V} (hp : B.test P) (b : Bool) :
    atSide B b (named B P) = P b := by
  ext v
  constructor
  · intro h
    exact h ⟨⟨P,hp⟩,rfl⟩
  intro h a
  rw [show a.val.val = P from a.property]
  exact h

theorem compact (b : Bool) : CosetCompact (atSide B b) := by
  intro A _ F ne cos dir
  apply S.compact F ne _ dir
  intro i
  obtain ⟨L,h⟩ := cos i
  exact ⟨⟨atSide B b L, at_unary B b L⟩,h⟩

#print axioms meet_rank
#print axioms ordered
#print axioms compact

end Graviterra.ScalarMeets
end

end ScalarMeets

section ScalarLift

/-!
# Graviterra — lifting an identification of ranked tests to a linear isomorphism

Under the model hypotheses of ScalarFibres, including independent readouts
and coset compactness, the identification lifts. The construction works with
arbitrary parameter sets of size below the uncountable cardinal of readouts.
A single equivalence carries every named test and intertwines every pair
of named operators whose graphs are interpreted by the same label.
-/

noncomputable section
namespace Graviterra.ScalarLift

open Set Function Cardinal Graviterra.ScalarWitness Graviterra.ScalarFibres
open Graviterra.ScalarMatch
open scoped Cardinal

variable {κ : Cardinal.{0}} {I X Y : Type} {D : Language}

/-- Every finite list in a one-point extension uses a finite
subset of the old pairs. No injectivity assumption is needed. -/
theorem unpack {Z : Type} [Fintype I] {s : Set Z} (a : Z) (u : I → Z)
    (hu : ∀ i, u i ∈ insert a s) :
    ∃ (t : Finset s) (f : I → Option ↥t),
      u = (plug (fun j : t => j.val.val) a) ∘ f := by
  classical
  have h (i) : ∃ j : Option s, u i = plug (fun j : s => j.val) a j := by
    rcases mem_insert_iff.mp (hu i) with he | he
    · exact ⟨none,he⟩
    exact ⟨some ⟨u i,he⟩,rfl⟩
  choose g hg using h
  let t := (Finset.univ.image g).eraseNone
  have into (i) : ∃ j : Option ↥t, u i = plug (fun v : t => v.val.val) a j := by
    rw [hg i]
    have hi : g i ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ i)
    cases eq : g i with
    | none => exact ⟨none,rfl⟩
    | some j =>
      rw [eq] at hi
      exact ⟨some ⟨j,Finset.mem_eraseNone.mpr hi⟩,rfl⟩
  choose f hf using into
  exact ⟨t,f,funext hf⟩

variable [AddCommGroup X] [AddCommGroup Y]
variable (M : Model D X κ) (N : Model D Y κ)

/-- Test every tuple assembled from this list of matched pairs. -/
def tests (l : List (X × Y)) : Prop :=
  ∀ {I : Type} [Fintype I] (u : I → X × Y), (∀ i, u i ∈ l) →
    ∀ P : D.Pred I, Prod.fst ∘ u ∈ M.ev P ↔ Prod.snd ∘ u ∈ N.ev P

theorem empty : tests M N [] := by
  intro I _ u h P
  have a : Prod.fst ∘ u = (0 : I → X) := funext fun i => by simpa using h i
  have b : Prod.snd ∘ u = (0 : I → Y) := funext fun i => by simpa using h i
  rw [a,b]
  exact iff_of_true (M.zero P) (N.zero P)

def fstOld {s : Set (X × Y)} (i : s) := i.val.1
def sndOld {s : Set (X × Y)} (i : s) := i.val.2

theorem agreed {s : Set (X × Y)} (hs : good (tests M N) s) :
    Same M N (fstOld (s := s)) (sndOld (s := s)) := by
  intro t P
  let l := t.toList.map (fun i : s => i.val)
  have hl : ∀ v ∈ l, v ∈ s := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact i.property
  exact hs l hl (fun j : t => j.val.val)
    (fun j => List.mem_map.mpr ⟨j.val, Finset.mem_toList.mpr j.property, rfl⟩) P

theorem adjoin {s : Set (X × Y)} {a : X} {b : Y}
    (h : ∀ c : Constraint D ↥s, a ∈ fibre M fstOld c ↔ b ∈ fibre N sndOld c) :
    good (tests M N) (insert (a,b) s) := by
  intro l hl I _ u hu P
  obtain ⟨t,f,he⟩ := unpack (a,b) u (fun i => hl _ (hu i))
  have hp := h ⟨t,D.pull f P⟩
  change plug (fun j : t => j.val.val.1) a ∈ M.ev (D.pull f P) ↔
    plug (fun j : t => j.val.val.2) b ∈ N.ev (D.pull f P) at hp
  rw [M.pull, N.pull] at hp
  have px : Prod.fst ∘ u = plug (fun j : t => j.val.val.1) a ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  have py : Prod.snd ∘ u = plug (fun j : t => j.val.val.2) b ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  rw [px,py]
  exact hp

theorem candidates (hκ : ℵ₀ < κ) (hxy : #(X ⊕ Y) ≤ κ) :
    Candidates (tests M N) κ := by
  refine ⟨empty M N, hxy, hκ, ?_⟩
  intro s _ hs a
  have h := agreed M N hs
  cases a with
  | inl x =>
    obtain ⟨p,d,hd,hb,hg⟩ := propose h x
    exact ⟨fun i => (x,p i), d, fun _ => rfl, hd, hb,
      fun i hi => adjoin M N (hg i hi)⟩
  | inr y =>
    obtain ⟨p,d,hd,hb,hg⟩ := propose (Same.symm _ _ _ _ h) y
    exact ⟨fun i => (p i, y), d, fun _ => rfl, hd, hb,
      fun i hi => adjoin M N (fun c => (hg i hi c).symm)⟩

def Named (F : X → X) (G : Y → Y) : Prop :=
  ∃ P : D.Pred Bool, (∀ u, u ∈ M.ev P ↔ F (u false) = u true) ∧
    (∀ u, u ∈ N.ev P ↔ G (u false) = u true)

def pair {Z : Type} (a b : Z) : Bool → Z
  | false => a
  | true => b

theorem named_pair {F : X → X} {G : Y → Y} (r : Named M N F G)
    (a b : X × Y) (h : tests M N [a,b]) : F a.1 = b.1 ↔ G a.2 = b.2 := by
  obtain ⟨P,hx,hy⟩ := r
  have hp := h (pair a b) (by intro i; cases i <;> simp [pair]) P
  rw [hx,hy] at hp
  exact hp

variable (K : Type) [Field K] [Module K X] [Module K Y]

/-- Scalar multiplication and the sum are represented in the common language. -/
structure LinearLanguage : Prop where
  scalar : ∀ k : K, Named M N (k • ·) (k • ·)
  sum : ∃ P : D.Pred (Option Bool),
    (∀ u, u ∈ M.ev P ↔ u (some false) + u (some true) = u none) ∧
    (∀ u, u ∈ N.ev P ↔ u (some false) + u (some true) = u none)

theorem linear (L : LinearLanguage M N K) : LinearTests (tests M N) K where
  eqn a b h := by
    simpa only [one_smul] using named_pair M N (L.scalar 1) a b h
  add a b c h := by
    obtain ⟨P,hx,hy⟩ := L.sum
    have hu : ∀ i, plug (pair a b) c i ∈ [a,b,c] := by
      rintro (_ | (_ | _)) <;> simp [pair, plug]
    have hp := h _ hu P
    rw [hx,hy] at hp
    exact hp.mp
  smul k a b h := (named_pair M N (L.scalar k) a b h).mp

def Interprets (g : X ≃ₗ[K] Y) : Prop :=
  ∀ {I : Type} [Fintype I] (P : D.Pred I) (u : I → X), u ∈ M.ev P ↔ g ∘ u ∈ N.ev P

/-- A single linear equivalence realizes the entire diagram and all
named operator identities, even if the family of tests is uncountable. -/
theorem lift {J : Type} (L : LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (hxy : #(X ⊕ Y) ≤ κ) (F : J → X → X) (G : J → Y → Y)
    (graph : ∀ j, Named M N (F j) (G j)) :
    ∃ g : X ≃ₗ[K] Y, Interprets M N K g ∧ ∀ j x, g (F j x) = G j (g x) := by
  obtain ⟨g,hg,he⟩ := simultaneous _ (candidates M N hκ hxy) (linear M N K L) F G
    (fun j a b h => (named_pair M N (graph j) a b h).mp)
  refine ⟨g,?_,he⟩
  intro I _ P u
  let p := fun i => (u i, g (u i))
  let l := (Finset.univ : Finset I).toList.map p
  have hl : ∀ v ∈ l, v ∈ range (fun x => (x, g x)) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨u i,rfl⟩
  exact hg l hl p (fun i =>
    List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),rfl⟩) P

#print axioms lift
#print axioms adjoin
#print axioms candidates

end Graviterra.ScalarLift

end
end ScalarLift

section ScalarExchange

/-!
# Graviterra — simultaneous exchange of named operators by an involution

On two copies of the model, an isomorphism realizing an exchange makes an
involution. This is the last algebraic step of the scalar exchange in
CONJUGACY.md. The identification of the function model with a double and
the calculation of ranks in its two interpretations are written arguments.
-/

noncomputable section
namespace Graviterra.ScalarExchange

open Set Function Cardinal Graviterra.ScalarFibres Graviterra.ScalarLift
open scoped Cardinal

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

def swapWith (g : V ≃ₗ[K] V) : (V × V) ≃ₗ[K] (V × V) where
  toFun x := (g.symm x.2, g x.1)
  invFun x := (g.symm x.2, g x.1)
  left_inv x := Prod.ext (g.symm_apply_apply x.1) (g.apply_symm_apply x.2)
  right_inv x := Prod.ext (g.symm_apply_apply x.1) (g.apply_symm_apply x.2)
  map_add' x y := Prod.ext (map_add g.symm x.2 y.2) (map_add g x.1 y.1)
  map_smul' k x := Prod.ext (map_smul g.symm k x.2) (map_smul g k x.1)

theorem twice (g : V ≃ₗ[K] V) : Involutive (swapWith g) :=
  fun x => Prod.ext (g.symm_apply_apply x.1) (g.apply_symm_apply x.2)

def double (F : V → V) (x : V × V) : V × V := (F x.1, F x.2)

def onBoth (P : Set (I → V)) (v : I → V × V) : Prop :=
  Prod.fst ∘ v ∈ P ∧ Prod.snd ∘ v ∈ P

theorem transport (g : V ≃ₗ[K] V) (F G : V → V)
    (h₁ : ∀ v, g (F v) = G (g v)) (h₂ : ∀ v, g (G v) = F (g v)) (x : V × V) :
    swapWith g (double F x) = double G (swapWith g x) := by
  refine Prod.ext ?_ (h₁ _)
  change g.symm (F x.2) = G (g.symm x.2)
  apply g.injective
  rw [h₂, g.apply_symm_apply, g.apply_symm_apply]

theorem fixed (g : V ≃ₗ[K] V) (P : Set (I → V))
    (h : ∀ u, u ∈ P ↔ g ∘ u ∈ P) (v : I → V × V) :
    onBoth P v ↔ onBoth P (swapWith g ∘ v) := by
  have back (u) : u ∈ P ↔ g.symm ∘ u ∈ P := by
    rw [h (g.symm ∘ u)]
    have e : g ∘ (g.symm ∘ u) = u := funext fun i => g.apply_symm_apply _
    rw [e]
  exact (and_comm.trans (and_congr (back _) (h _)))

variable {κ : Cardinal.{0}} {D : Language} (M N : Model D V κ)

/-- Matching the two orientations of the operator pairs at once is
essential. A lift of the forward direction alone need not exchange them. -/
theorem exchange (L : LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (hv : #(V ⊕ V) ≤ κ) (F G : J → V → V)
    (fwd : ∀ j, Named M N (F j) (G j)) (rev : ∀ j, Named M N (G j) (F j)) :
    ∃ h : (V × V) ≃ₗ[K] (V × V), Involutive h ∧
      (∀ j x, h (double (F j) x) = double (G j) (h x)) ∧
      (∀ j x, h (double (G j) x) = double (F j) (h x)) ∧
      ∀ {I : Type} [Fintype I] (P : D.Pred I), M.ev P = N.ev P →
        ∀ v, onBoth (M.ev P) v ↔ onBoth (M.ev P) (h ∘ v) := by
  have named : ∀ i, Named M N (Sum.elim F G i) (Sum.elim G F i) := by
    rintro (j|j)
    · exact fwd j
    · exact rev j
  obtain ⟨g,hg,he⟩ := ScalarLift.lift M N K L hκ hv (Sum.elim F G) (Sum.elim G F) named
  refine ⟨swapWith g, twice g, fun j => transport g _ _ (he (.inl j)) (he (.inr j)),
    fun j => transport g _ _ (he (.inr j)) (he (.inl j)), ?_⟩
  intro I _ P hP
  apply fixed
  intro u
  have h := hg P u
  rw [← hP] at h
  exact h

/-- A central scalar can never be the image of a moved operator
under a conjugator preserving the class of all ambient maps. -/
theorem obstruction {Z : Type} (ambient : Set (Z → Z)) (U C L : Z → Z) (g : Z ≃ Z)
    (moved : ∃ x, L (U x) ≠ U (L x)) (inner : L ∈ ambient)
    (central : ∀ T ∈ ambient, ∀ x, T (C x) = C (T x))
    (conj : ∀ x, g (U x) = C (g x)) :
    ¬ ∀ T ∈ ambient, g ∘ T ∘ g.symm ∈ ambient := by
  intro preserves
  obtain ⟨x,hx⟩ := moved
  apply hx
  apply g.injective
  have h := central _ (preserves L inner) (g x)
  rw [← conj] at h
  simpa only [comp_apply, Equiv.symm_apply_apply, ← conj] using h

#print axioms exchange
#print axioms obstruction
#print axioms transport
#print axioms fixed

end Graviterra.ScalarExchange

end
end ScalarExchange

section ScalarPairs

/-!
# Graviterra — building two matching models from finite predicates

The predicates are pairs of concrete subsets of powers of the same space.
The only comparison needed between the sides is equality of ranks for
unary tests. The other hypotheses are the usual closure rules for a
positive primitive language and the arithmetic geometry.
-/

noncomputable section
namespace Graviterra.ScalarPairs

open Set Function Cardinal ScalarWitness ScalarFibres ScalarMeets ScalarLift
open scoped Cardinal

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}

abbrev Pair (V I : Type) := Bool → Set (I → V)

def subst (f : I → J) (P : Pair V I) : Pair V J := fun b => {u | u ∘ f ∈ P b}

def forget (P : Pair V (Option I)) : Pair V I := fun b => {u | ∃ v, plug u v ∈ P b}

def cap (P Q : Pair V I) : Pair V I := fun b => P b ∩ Q b

def graphPair (F : Bool → V → V) : Pair V Bool :=
  fun b => {u | F b (u false) = u true}

def plusPair (V : Type) [AddCommGroup V] : Pair V (Option Bool) :=
  fun _ => {u | u (some false) + u (some true) = u none}

structure System (S : Space V κ) where
  basis : Basis S
  term : {I : Type} → Pair V I → Prop
  full : ∀ {I : Type} [Fintype I], term (fun _ => (univ : Set (I → V)))
  conj : ∀ {I : Type} [Fintype I] {P Q : Pair V I}, term P → term Q → term (cap P Q)
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → J) {P : Pair V I},
    term P → term (subst f P)
  drop : ∀ {I : Type} [Fintype I] {P : Pair V (Option I)}, term P → term (forget P)
  direction : ∀ {I : Type} [Fintype I] {P : Pair V (Option I)},
    term P → basis.test (fun b => vert (P b))
  label : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b, S.G.label (P b)
  zero : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b, 0 ∈ P b
  add : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b {u v}, u ∈ P b → v ∈ P b → u + v ∈ P b
  diff : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b {u v}, u ∈ P b → v ∈ P b → u - v ∈ P b

variable (D : System S)

def Pred (I : Type) := {P : Pair V I // ∀ [Fintype I], D.term P}

open scoped Classical in
def pull (f : I → J) (P : Pred D I) : Pred D J :=
  if h : Finite I then
    ⟨subst f P.val, by
      let _ := Fintype.ofFinite I
      exact fun [_] => D.pull f P.property⟩
  else ⟨fun _ => univ, fun [_] => D.full⟩

def lang : Language where
  Pred := Pred D
  Unary := Set (Atom D.basis)
  order := fun A B => atSide D.basis false A ⊆ atSide D.basis false B
  infs A := ⋃₀ A
  direction P := named D.basis (fun b => vert (P.val b))
  full := ⟨fun _ => univ, fun [_] => D.full⟩
  both P Q := ⟨cap P.val Q.val, fun [_] => D.conj P.property Q.property⟩
  pull f P := pull D f P
  drop P := ⟨forget P.val, fun [_] => D.drop P.property⟩

def model (b : Bool) : Model (lang D) V κ where
  G := S.G
  sub := atSide D.basis b
  ev P := P.val b
  ordered A B := ScalarMeets.ordered D.basis A B false b
  meets := meet_side D.basis b
  unary := at_unary D.basis b
  label P := D.label P.property b
  zero P := D.zero P.property b
  add P := D.add P.property b
  diff P := D.diff P.property b
  direction P := named_side D.basis (D.direction P.property) b
  full := rfl
  both _ _ := rfl
  pull := by
    intro I J _ _ f P u
    change u ∈ (pull D f P).val b ↔ u ∘ f ∈ P.val b
    unfold Graviterra.ScalarPairs.pull
    erw [dite_eq_left (inferInstance : Finite I)]
    rfl
  drop _ _ := Iff.rfl
  compact := ScalarMeets.compact D.basis b

lemma graph {F : Bool → V → V} (h : D.term (graphPair F)) :
    Named (model D false) (model D true) (F false) (F true) :=
  ⟨⟨graphPair F, fun [_] => h⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

variable (K : Type) [Field K] [Module K V]

structure Linear : Prop where
  scalar : ∀ a : K, D.term (graphPair (fun _ => (a • ·)))
  add : D.term (plusPair V)

lemma linear (h : Linear D K) : LinearLanguage (model D false) (model D true) K :=
  ⟨fun a => graph D (h.scalar a), ⟨⟨plusPair V, fun [_] => h.add⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩

theorem implement (h : Linear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V, ∀ {I : Type} [Fintype I] {P : Pair V I}, D.term P →
      ∀ u : I → V, u ∈ P false ↔ g ∘ u ∈ P true := by
  obtain ⟨g,hg,_⟩ := ScalarLift.lift _ _ K (linear D K h) hκ size
    (fun _ : Empty => id) (fun _ : Empty => id) (fun a => a.elim)
  exact ⟨g,fun {_} [_] {P} hp => hg ⟨P,fun [_] => hp⟩⟩

open ScalarExchange in
theorem exchange (h : Linear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ)
    (F : J → Bool → V → V) (fwd : ∀ j, D.term (graphPair (F j)))
    (rev : ∀ j, D.term (graphPair (F j ∘ Bool.not))) :
    ∃ g : (V × V) ≃ₗ[K] (V × V), Involutive g ∧
      (∀ j x, g (double (F j false) x) = double (F j true) (g x)) ∧
      (∀ j x, g (double (F j true) x) = double (F j false) (g x)) ∧
      ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.term (fun _ => P) →
        ∀ v, onBoth P v ↔ onBoth P (g ∘ v) := by
  obtain ⟨g,hi,h₁,h₂,hg⟩ := ScalarExchange.exchange _ _ (linear D K h) hκ size
    (fun j => F j false) (fun j => F j true) (fun j => graph D (fwd j))
    (fun j => graph D (rev j))
  exact ⟨g,hi,h₁,h₂,fun {_} [_] {P} hp => hg ⟨fun _ => P,fun [_] => hp⟩ rfl⟩

#print axioms model
#print axioms implement
#print axioms exchange

end Graviterra.ScalarPairs
end

end ScalarPairs
