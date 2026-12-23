module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graviterra — algebraic tensor spaces for independent composition

Start with the free module on tuples and quotient by the two usual
multilinearity relations in each slot. The pure-word map is multilinear,
spans the quotient, and every multilinear map into any module factors
uniquely through it. No dimension bound or fixed basis is used.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Set Finsupp
universe u v w z
variable (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V]
  (I : Type w)

inductive Relation : ((I → V) →₀ K) → Prop
  | add [DecidableEq I] (x : I → V) (i : I) (a b : V) : Relation
      (single (update x i (a+b)) 1 - (single (update x i a) 1 + single (update x i b) 1))
  | smul [DecidableEq I] (x : I → V) (i : I) (r : K) (a : V) : Relation
      (single (update x i (r • a)) 1 - r • single (update x i a) 1)

def relations : Submodule K ((I → V) →₀ K) := Submodule.span K {x | Relation K V I x}

abbrev Tensor := ((I → V) →₀ K) ⧸ relations K V I

variable {V I}

def word : MultilinearMap (RingHom.id K) (fun _ : I => V) (Tensor K V I) where
  toFun x := (relations K V I).mkQ (single x 1)
  map_update_add' x i a b := by
    rw [← map_add,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relation.add x i a b)
  map_update_smul' x i r a := by
    rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relation.smul x i r a)

variable {K} {W : Type z} [AddCommGroup W] [Module K W]

def lift (f : MultilinearMap (RingHom.id K) (fun _ : I => V) W) : Tensor K V I →ₗ[K] W :=
  (relations K V I).liftQ (linearCombination K f) (by
    apply Submodule.span_le.mpr
    intro x hx
    change Relation K V I x at hx
    change linearCombination K f x = 0
    cases hx with
    | add x i a b =>
      rw [map_sub,map_add,linearCombination_single,linearCombination_single,
        linearCombination_single,one_smul,one_smul,one_smul,f.map_update_add,sub_self]
    | smul x i r a =>
      rw [map_sub,map_smul,linearCombination_single,linearCombination_single,one_smul,
        one_smul,f.map_update_smul,RingHom.id_apply,sub_self])

@[simp] theorem lift_word (f : MultilinearMap (RingHom.id K) (fun _ : I => V) W) (x : I → V) :
    lift f (word K x) = f x := by
  change linearCombination K f (single x 1) = _
  rw [linearCombination_single,one_smul]

theorem induction {p : Tensor K V I → Prop} (t : Tensor K V I) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : K) (x : I → V), p (a • word K x)) : p t := by
  refine Submodule.Quotient.induction_on _ t ?_
  intro q
  change p ((relations K V I).mkQ q)
  induction q using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | single x a =>
    have e : single x a = a • single x (1 : K) := by rw [smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul]
    exact smul a x

theorem word_span (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V]
    (I : Type w) :
    Submodule.span K (range (word K : MultilinearMap (RingHom.id K) (fun _ : I => V) (Tensor K V I))) = ⊤ := by
  apply top_unique
  intro t _
  exact induction t (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun a x => Submodule.smul_mem _ a (Submodule.subset_span (mem_range_self x)))

theorem ext {L M : Tensor K V I →ₗ[K] W} (h : ∀ x : I → V, L (word K x) = M (word K x)) :
    L = M := by
  apply LinearMap.ext
  intro t
  induction t using induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul a x => rw [map_smul,map_smul,h x]

theorem universal (f : MultilinearMap (RingHom.id K) (fun _ : I => V) W) :
    ∃! L : Tensor K V I →ₗ[K] W, ∀ x, L (word K x) = f x :=
  ⟨lift f, lift_word f, fun _ h => ext fun x => (h x).trans (lift_word f x).symm⟩

end Graviterra.TensorDetection
end

/-!
# Graviterra — tensor subspaces and one shared alternative

The power of a subspace is the span of the pure words with all slots
in that subspace. It is exactly the range of an injective linear map
from its own algebraic tensor space. Observations sum such powers.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} {W : Type z} [AddCommGroup W] [Module K W]

def tensorMap (I : Type w) (T : V →ₗ[K] W) : Tensor K V I →ₗ[K] Tensor K W I :=
  lift ((word K).compLinearMap (fun _ => T))

@[simp] theorem tensorMap_word (T : V →ₗ[K] W) (x : I → V) :
    tensorMap I T (word K x) = word K (T ∘ x) := lift_word _ x

theorem tensorMap_injective (I : Type w) {T : V →ₗ[K] W} (h : Injective T) :
    Injective (tensorMap I T) := by
  obtain ⟨U,hu⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have e : (tensorMap I U).comp (tensorMap I T) = LinearMap.id := by
    apply ext
    intro x
    rw [LinearMap.comp_apply,tensorMap_word,tensorMap_word,LinearMap.id_apply]
    exact congrArg (word K) (funext fun i => LinearMap.congr_fun hu (x i))
  exact LeftInverse.injective (g := tensorMap I U) (fun t => LinearMap.congr_fun e t)

def power (I : Type w) (A : Submodule K V) : Submodule K (Tensor K V I) :=
  Submodule.span K ((word K) '' {x : I → V | ∀ i, x i ∈ A})

def record (I : Type w) (S : Set (Submodule K V)) : Submodule K (Tensor K V I) :=
  ⨆ A ∈ S, power I A

variable {A B : Submodule K V} {P : Submodule K (Tensor K V I)}
  {S T : Set (Submodule K V)}

theorem word_mem {x : I → V} (h : ∀ i, x i ∈ A) : word K x ∈ power I A :=
  Submodule.subset_span ⟨x,h,rfl⟩

theorem power_le : power I A ≤ P ↔ ∀ x : I → V, (∀ i, x i ∈ A) → word K x ∈ P := by
  constructor
  · exact fun h _ hx => h (word_mem hx)
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem power_range (I : Type w) (A : Submodule K V) :
    power I A = LinearMap.range (tensorMap I A.subtype) := by
  refine le_antisymm (power_le.mpr ?_) ?_
  · intro x hx
    exact ⟨word K (fun i => (⟨x i,hx i⟩ : A)),tensorMap_word _ _⟩
  rintro _ ⟨t,rfl⟩
  induction t using induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x =>
    rw [map_smul,tensorMap_word]
    exact Submodule.smul_mem _ _ (word_mem (fun i => (x i).property))

theorem power_embedding (I : Type w) (A : Submodule K V) :
    Injective (tensorMap I A.subtype) ∧ power I A = LinearMap.range (tensorMap I A.subtype) :=
  ⟨tensorMap_injective I A.subtype_injective,power_range I A⟩

theorem power_mono (I : Type w) (h : A ≤ B) : power I A ≤ power I B :=
  power_le.mpr fun _ hx => word_mem fun i => h (hx i)

theorem power_top (I : Type w) : power I (⊤ : Submodule K V) = ⊤ := by
  refine top_unique ?_
  rw [← word_span K V I]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact word_mem (fun _ => Submodule.mem_top)

theorem power_bot (I : Type w) [Nonempty I] : power I (⊥ : Submodule K V) = ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact bot_unique (power_le.mpr fun _ hx => (word K).map_coord_zero i (hx i))

theorem record_le : record I S ≤ P ↔ ∀ A ∈ S, power I A ≤ P := by
  simp only [record,iSup_le_iff]

theorem member (I : Type w) (h : A ∈ S) : power I A ≤ record I S :=
  record_le.mp le_rfl A h

theorem empty_eq_zero (I : Type w) [Nonempty I] :
    record I (∅ : Set (Submodule K V)) = record I ({⊥} : Set (Submodule K V)) := by
  simp [record,power_bot]

end Graviterra.TensorDetection
end

/-!
# Graviterra — product witnesses and the finite reconstruction theorem

Each slot chooses its own vector and its own separating functional.
Their product factors through the algebraic tensor space. Surjecting
the slot set onto the alternatives allows any surplus slots and works
over every field, including every finite field.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} {J : Type z} [Fintype I] {C : Submodule K V}

def product (f : I → V →ₗ[K] K) : Tensor K V I →ₗ[K] K :=
  lift ((MultilinearMap.mkPiAlgebra K I K).compLinearMap f)

theorem product_word (f : I → V →ₗ[K] K) (x : I → V) :
    product f (word K x) = ∏ i, f i (x i) := lift_word _ x

omit [Fintype I] in
theorem separate {A : Submodule K V} (h : ¬ C ≤ A) :
    ∃ x ∈ C, ∃ f : V →ₗ[K] K, A ≤ LinearMap.ker f ∧ f x = 1 := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (show ¬ (C : Set V) ⊆ A from h)
  obtain ⟨f,hf,e⟩ := (0 : A →ₗ[K] K).exists_extend_of_notMem hn 1
  exact ⟨x,hx,f,fun y hy => LinearMap.congr_fun hf ⟨y,hy⟩,e⟩

theorem witness (A : I → Submodule K V) (h : ∀ i, ¬ C ≤ A i) :
    ∃ x : I → V, (∀ i, x i ∈ C) ∧ ∃ f : I → V →ₗ[K] K,
      (⨆ i, power I (A i)) ≤ LinearMap.ker (product f) ∧ product f (word K x) = 1 := by
  choose x hx f hf e using fun i => separate (h i)
  refine ⟨x,hx,f,iSup_le ?_,?_⟩
  · intro i
    apply power_le.mpr
    intro y hy
    rw [LinearMap.mem_ker,product_word]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i (hy i))
  rw [product_word]
  exact Finset.prod_eq_one (fun i _ => e i)

theorem reconstruction (A : I → Submodule K V) :
    power I C ≤ ⨆ i, power I (A i) ↔ ∃ i, C ≤ A i := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨x,hx,f,hf,e⟩ := witness A bad
    exact one_ne_zero (e.symm.trans (hf (h (word_mem hx))))
  rintro ⟨i,hi⟩
  exact (power_mono I hi).trans (le_iSup (fun i => power I (A i)) i)

omit [Fintype I] in
theorem record_range (I : Type w) (A : J → Submodule K V) :
    record I (range A) = ⨆ j, power I (A j) := by
  refine le_antisymm (record_le.mpr ?_) (iSup_le fun j => member I (mem_range_self j))
  rintro _ ⟨j,rfl⟩
  exact le_iSup (fun j => power I (A j)) j

theorem detect_cover {S : Set (Submodule K V)} (A : I → Submodule K V)
    (cover : range A = S) : power I C ≤ record I S ↔ ∃ a ∈ S, C ≤ a := by
  rw [← cover,record_range,reconstruction]
  exact ⟨fun ⟨i,h⟩ => ⟨_,mem_range_self i,h⟩,fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩⟩

theorem slots {α : Type z} {S : Set α} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ Fintype.card I) : ∃ A : I → α, range A = S := by
  let := h.fintype
  let : Nonempty S := ne.to_subtype
  have le : Fintype.card S ≤ Fintype.card I := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨fun i => (invFun e i).val,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (invFun e i).property
  intro x hx
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (leftInverse_invFun e.injective ⟨x,hx⟩)⟩

theorem detect {S : Set (Submodule K V)} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ Fintype.card I) :
    power I C ≤ record I S ↔ ∃ a ∈ S, C ≤ a := by
  obtain ⟨A,e⟩ := slots h ne n
  exact detect_cover A e

theorem at_degree {m : ℕ} {S : Set (Submodule K V)} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ m) :
    power (Fin m) C ≤ record (Fin m) S ↔ ∃ a ∈ S, C ≤ a :=
  detect h ne (by rwa [Fintype.card_fin])

end Graviterra.TensorDetection
end

/-!
# Graviterra — maximal alternatives and their down-set

The order argument is independent of tensor spaces. It also applies
to infinite families with finitely many cofinal maximal members.
-/

namespace Graviterra.TensorDetection
open Set
universe v
variable {α : Type v} [PartialOrder α] {S T : Set α} {a : α}

def down (S : Set α) := {a | ∃ b ∈ S, a ≤ b}
def peaks (S : Set α) := {a | Maximal (· ∈ S) a}

theorem below (h : a ∈ S) : a ∈ down S := ⟨a,h,le_rfl⟩

theorem peaks_sub : peaks S ⊆ S := fun _ h => h.1

theorem down_le : down S ⊆ down T ↔ S ⊆ down T := by
  refine ⟨fun h _ x => h (below x),?_⟩
  rintro h _ ⟨b,hb,le⟩
  obtain ⟨c,hc,e⟩ := h hb
  exact ⟨_,hc,le.trans e⟩

theorem down_mono (h : S ⊆ T) : down S ⊆ down T :=
  down_le.mpr (fun _ x => below (h x))

theorem peaks_down (S : Set α) : peaks (down S) = peaks S := by
  ext x
  constructor
  · rintro ⟨⟨b,hb,le⟩,maxi⟩
    have e : b = x := le_antisymm (maxi (below hb) le) le
    exact ⟨e ▸ hb,fun _ ha => maxi (below ha)⟩
  rintro ⟨hx,m⟩
  refine ⟨below hx,?_⟩
  rintro _ ⟨a,ha,h⟩ l
  exact h.trans (m ha (l.trans h))

structure Based (S : Set α) : Prop where
  finite : (peaks S).Finite
  nonempty : (peaks S).Nonempty
  covers : S ⊆ down (peaks S)

theorem based (h : S.Finite) (ne : S.Nonempty) : Based S := by
  refine ⟨h.subset peaks_sub,h.exists_maximal ne,?_⟩
  intro a ha
  obtain ⟨b,le,hb⟩ := h.exists_le_maximal ha
  exact ⟨_,hb,le⟩

theorem Based.down_peaks (h : Based S) : down (peaks S) = down S :=
  Subset.antisymm (down_mono peaks_sub) (down_le.mpr h.covers)

theorem Based.peaks_iff (h : Based S) (k : Based T) :
    peaks S = peaks T ↔ down S = down T := by
  constructor
  · exact fun e => h.down_peaks.symm.trans ((congrArg down e).trans k.down_peaks)
  exact fun e => (peaks_down S).symm.trans ((congrArg peaks e).trans (peaks_down T))

end Graviterra.TensorDetection


/-!
# Graviterra — exact finite reconstruction under tensor composition

A nonempty finite family is recovered up to its maximal members from
any single degree at least their number. In an inclusion test only the
target family needs finitely many cofinal maximal members. The space,
field and multiplicities are unrestricted. The sequence is indexed by
n starting at zero, with entry n representing the positive degree n+1.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {S T : Set (Submodule K V)} {C : Submodule K V} {n : ℕ}

def grades (S : Set (Submodule K V)) (n : ℕ) := record (Fin (n+1)) S

def decode (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) : Set (Submodule K V) :=
  {C | ∀ n, power (Fin (n+1)) C ≤ W n}

theorem adjunction (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) :
    grades S ≤ W ↔ S ⊆ decode W :=
  ⟨fun le C h n => record_le.mp (le n) C h,
    fun h n => record_le.mpr fun _ e => h e n⟩

theorem record_down (I : Type w) (h : down T ⊆ down S) : record I T ≤ record I S := by
  apply record_le.mpr
  intro B hb
  obtain ⟨A,ha,le⟩ := h (below hb)
  exact (power_mono I le).trans (member I ha)

theorem record_peaks (I : Type w) (h : Based S) : record I (peaks S) = record I S :=
  le_antisymm (record_down I h.down_peaks.subset) (record_down I h.down_peaks.symm.subset)

theorem recover (h : Based S) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ C ∈ down S := by
  rw [← record_peaks (Fin n) h,← h.down_peaks]
  exact at_degree h.finite h.nonempty size

theorem degree_le (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ down T ⊆ down S :=
  ⟨fun le => down_le.mpr fun C hc => (recover h size).mp (record_le.mp le C hc),
    record_down _⟩

theorem decode_grades (h : Based S) : decode (grades S) = down S := by
  ext C
  constructor
  · intro hc
    exact (recover h (Nat.le_succ _)).mp (hc _)
  rintro ⟨A,ha,le⟩ i
  exact (power_mono _ le).trans (member _ ha)

theorem grades_le (h : Based S) : grades T ≤ grades S ↔ down T ⊆ down S := by
  rw [adjunction,decode_grades h,down_le]

theorem enough (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ grades T ≤ grades S :=
  (degree_le h size).trans (grades_le h).symm

theorem degree_eq (hs : Based S) (ht : Based T)
    (s : (peaks S).ncard ≤ n) (t : (peaks T).ncard ≤ n) :
    record (Fin n) S = record (Fin n) T ↔ peaks S = peaks T := by
  rw [hs.peaks_iff ht,le_antisymm_iff,degree_le ht t,degree_le hs s]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

theorem grades_eq (hs : Based S) (ht : Based T) :
    grades S = grades T ↔ peaks S = peaks T := by
  rw [hs.peaks_iff ht,le_antisymm_iff,grades_le ht,grades_le hs]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

theorem finite_recovery (hs : S.Finite) (ne : S.Nonempty) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ ∃ A ∈ S, C ≤ A :=
  recover (based hs ne) size

theorem finite_classification (hs : S.Finite) (ns : S.Nonempty)
    (ht : T.Finite) (nt : T.Nonempty) :
    (∀ n : ℕ, 0 < n → record (Fin n) S = record (Fin n) T) ↔ peaks S = peaks T := by
  rw [← grades_eq (based hs ns) (based ht nt)]
  constructor
  · exact fun h => funext fun n => h _ (Nat.succ_pos n)
  intro h n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact congrFun h k

theorem closure_record (S : Set (Submodule K V)) :
    grades (decode (grades S)) = grades S := by
  refine le_antisymm ((adjunction _).mpr (Subset.refl _)) ?_
  have h : S ⊆ decode (grades S) := (adjunction _).mp le_rfl
  exact fun n => record_down _ (down_mono h)

end Graviterra.TensorDetection
end

/-!
# Graviterra — which product statistics does one order determine?

An observation space is a real linear subspace of functions on the
parameter set. If each coordinate is a linear combination of quadratic
monomials, observing one positive order supplies every smaller positive
order. With known mass this includes products of affine coordinates.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open Set
universe u v w
variable {Ω : Type u} {J : Type v} {A : Type w} {m n : ℕ}
  {G : J → Ω → ℝ} {P : Submodule ℝ (Ω → ℝ)}

def Products (G : J → Ω → ℝ) (P : Submodule ℝ (Ω → ℝ)) (n : ℕ) : Prop :=
  ∀ a : Fin n → J, (∏ i, G (a i)) ∈ P

def affine (G : J → Ω → ℝ) : Submodule ℝ (Ω → ℝ) := Submodule.span ℝ (insert 1 (range G))

def Expanded (G : J → Ω → ℝ) : Prop :=
  ∀ j, G j ∈ Submodule.span ℝ (range (fun p : J × J => G p.1 * G p.2))

def residual (P : Submodule ℝ (Ω → ℝ)) (g : Ω → ℝ) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | f * g ∈ P}
  zero_mem' := by rw [mem_ofPred_eq,zero_mul]; exact P.zero_mem
  add_mem' := by
    intro f h hf hh
    rw [mem_ofPred_eq,add_mul]
    exact P.add_mem hf hh
  smul_mem' := by
    intro c f hf
    rw [mem_ofPred_eq,smul_mul_assoc]
    exact P.smul_mem c hf

theorem products_succ :
    Products G P (n+1) ↔ ∀ j (a : Fin n → J), G j * ∏ i, G (a i) ∈ P := by
  constructor
  · intro h j a
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using h (Fin.cons j a)
  intro h a
  rw [Fin.prod_univ_succ]
  exact h _ (fun i => a i.succ)

theorem Products.lower (h : Products G P (n+2)) (quad : Expanded G) :
    Products G P (n+1) := by
  apply products_succ.mpr
  intro j a
  have le : Submodule.span ℝ (range (fun p : J × J => G p.1 * G p.2)) ≤
      residual P (∏ i, G (a i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,s⟩,rfl⟩
    change G r * G s * ∏ i, G (a i) ∈ P
    rw [mul_assoc]
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using
      (products_succ.mp h r (Fin.cons s a))
  exact le (quad j)

theorem Products.down (h : Products G P n) (mass : (1 : Ω → ℝ) ∈ P)
    (quad : Expanded G) (le : m ≤ n) : Products G P m := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    apply ih
    cases k with
    | zero => intro a; simpa using mass
    | succ k => exact h.lower quad

theorem affine_step (h : Products G P n) (k : Products G P (n+1))
    {f : Ω → ℝ} (hf : f ∈ affine G) : Products G (residual P f) n := by
  intro a
  have le : affine G ≤ residual P (∏ i, G (a i)) := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨j,rfl⟩)
    · change 1 * (∏ i, G (a i)) ∈ P
      rw [one_mul]
      exact h a
    exact products_succ.mp k j a
  change (∏ i, G (a i)) * f ∈ P
  rw [mul_comm]
  exact le hf

theorem tests {D : A → Ω → ℝ} (hd : ∀ a, D a ∈ affine G) (s : Finset A)
    (h : ∀ k ≤ s.card, Products G P k) : (∏ a ∈ s, D a) ∈ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.prod_empty]
    simpa using h 0 (Nat.zero_le _) Fin.elim0
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [Finset.prod_insert ha,mul_comm]
    apply ih (P := residual P (D a))
    intro k hk
    exact affine_step (h k (by omega)) (h (k+1) (by omega)) (hd a)

theorem Products.tests {D : A → Ω → ℝ} (h : Products G P n) (mass : (1 : Ω → ℝ) ∈ P)
    (quad : Expanded G) (hd : ∀ a, D a ∈ affine G) (s : Finset A) (le : s.card ≤ n) :
    (∏ a ∈ s, D a) ∈ P :=
  Law.tests hd s (fun _ hk => h.down mass quad (hk.trans le))

end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — finite support certificates and interpolation

A nonnegative test vanishing at exactly one parameter exposes that
parameter. Products test containment of the support in a finite set.
Deleting one factor at a time interpolates arbitrary values there.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
universe u
variable {Ω : Type u} {D : Ω → Ω → ℝ} {P : Submodule ℝ (Ω → ℝ)}

structure Exposes (D : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ a x, 0 ≤ D a x
  vanishes : ∀ a x, D a x = 0 ↔ x = a

namespace Exposes
variable (h : Exposes D)
include h

theorem positive (s : Finset Ω) : 0 ≤ (∏ a ∈ s, D a) := by
  intro x
  rw [Finset.prod_apply]
  exact Finset.prod_nonneg (fun a _ => h.nonneg a x)

theorem support (s : Finset Ω) (x : Ω) : (∏ a ∈ s, D a) x = 0 ↔ x ∈ s := by
  rw [Finset.prod_apply,Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨a,ha,e⟩ => (h.vanishes a x).mp e ▸ ha,
    fun hx => ⟨x,hx,(h.vanishes x x).mpr rfl⟩⟩

theorem interpolate (s : Finset Ω) (obs : ∀ t ⊆ s, (∏ a ∈ t, D a) ∈ P)
    (g : Ω → ℝ) : ∃ f ∈ P, ∀ x ∈ s, f x = g x := by
  classical
  let L := fun x => ∏ a ∈ s.erase x, D a
  let c := fun x => g x / L x x
  refine ⟨∑ x ∈ s, c x • L x,
    P.sum_mem (fun x _ => P.smul_mem (c x) (obs _ (Finset.erase_subset x s))),?_⟩
  intro x hx
  have ne : L x x ≠ 0 := fun e => Finset.notMem_erase x s ((h.support _ x).mp e)
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x hx]
  · exact div_mul_cancel₀ (g x) ne
  intro a _ ha
  have z : L a x = 0 := (h.support _ x).mpr (Finset.mem_erase.mpr ⟨Ne.symm ha,hx⟩)
  rw [Pi.smul_apply,z,smul_zero]

end Exposes
end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — uniqueness against unrestricted probability measures

Equality of one order implies agreement on the linear space generated
by its coordinates. Nonnegative exposing products force both measures
onto the given finite set. On that set we can interpolate every event
indicator and hence recover the measure. No support-size hypothesis
is placed on the competing measure.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter Set
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {J : Type v} {n : ℕ}
  {D : Ω → Ω → ℝ} {G : J → Ω → ℝ} {s : Finset Ω}

def agreement (μ ν : Measure Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | Integrable f μ ∧ Integrable f ν ∧ (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  zero_mem' := ⟨integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,kf,ef⟩ ⟨hg,kg,eg⟩
    exact ⟨hf.add hg,kf.add kg,by rw [integral_add' hf hg,integral_add' kf kg,ef,eg]⟩
  smul_mem' := by
    rintro c f ⟨hf,kf,ef⟩
    refine ⟨hf.smul c,kf.smul c,?_⟩
    simp only [Pi.smul_apply,integral_smul,ef]

variable {μ ν : Measure Ω}

theorem force_support (h : Exposes D) (support : ∀ᵐ x ∂μ, x ∈ s)
    (eq : (∏ a ∈ s, D a) ∈ agreement μ ν) : ∀ᵐ x ∂ν, x ∈ s := by
  have z : (∏ a ∈ s, D a) =ᵐ[μ] 0 :=
    support.mono fun x hx => (h.support s x).mpr hx
  have u := (integral_eq_zero_iff_of_nonneg (h.positive s) eq.1).mpr z
  have v := (integral_eq_zero_iff_of_nonneg (h.positive s) eq.2.1).mp (eq.2.2.symm.trans u)
  exact v.mono fun x hx => (h.support s x).mp hx

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem agreement_one : (1 : Ω → ℝ) ∈ agreement μ ν :=
  ⟨integrable_const _,integrable_const _,by simp⟩

theorem unique_of_tests (h : Exposes D) (support : ∀ᵐ x ∂μ, x ∈ s)
    (obs : ∀ t ⊆ s, (∏ a ∈ t, D a) ∈ agreement μ ν) : μ = ν := by
  have other := force_support h support (obs s (Finset.Subset.refl _))
  apply Measure.ext
  intro U hu
  obtain ⟨f,hf,e⟩ := h.interpolate s obs (U.indicator 1)
  have a : f =ᵐ[μ] U.indicator 1 := support.mono e
  have b : f =ᵐ[ν] U.indicator 1 := other.mono e
  have eq := (integral_congr_ae a).symm.trans (hf.2.2.trans (integral_congr_ae b))
  rw [integral_indicator_one hu,integral_indicator_one hu,measureReal_eq_measureReal_iff] at eq
  exact eq

theorem unique (quad : Expanded G) (h : Exposes D) (tests : ∀ x, D x ∈ affine G)
    (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (obs : Products G (agreement μ ν) n) : μ = ν :=
  unique_of_tests h support fun t ht =>
    obs.tests agreement_one quad tests t ((Finset.card_le_card ht).trans size)

end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — symmetric idempotents admit affine exposing coordinates

Orthogonal projectors are represented by their real entries in a fixed
orthonormal basis. Idempotence supplies the quadratic expansion of each
entry. Symmetry then makes squared Frobenius distance affine on the
parameter set, including the zero projector and projectors of any rank.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open Set
universe v

abbrev Projection (I : Type v) [Fintype I] :=
  {p : I → I → ℝ // (∀ i j, p i j = p j i) ∧ (∀ i j, ∑ k, p i k * p k j = p i j)}

namespace Projection
variable {I : Type v} [Fintype I]

def entry (a : I × I) (x : Projection I) := x.val a.1 a.2

def discrepancy (q x : Projection I) :=
  ∑ i, ∑ j, (x.val i j - q.val i j)^2

theorem expansion (I : Type v) [Fintype I] : Expanded (entry (I := I)) := by
  rintro ⟨i,j⟩
  have e : entry (i,j) = ∑ k, entry (i,k) * entry (k,j) := by
    funext x
    rw [Finset.sum_apply]
    exact (x.property.2 i j).symm
  rw [e]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.subset_span ⟨((i,k),(k,j)),rfl⟩

theorem row_square (x : Projection I) (i : I) :
    ∑ j, (x.val i j)^2 = x.val i i := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (x.property.2 i i)
  intro j _
  rw [sq,x.property.1 j i]

theorem bounded (x : Projection I) (i j : I) : |x.val i j| ≤ 1 := by
  have h (k : I) : (x.val i k)^2 ≤ x.val i i :=
    (Finset.single_le_sum (f := fun k => (x.val i k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (row_square x i)
  have d : x.val i i ≤ 1 := by nlinarith only [h i]
  exact abs_le.mpr ⟨by nlinarith only [h j,d],by nlinarith only [h j,d]⟩

theorem exposes (I : Type v) [Fintype I] : Exposes (discrepancy (I := I)) := by
  constructor
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro q x
  constructor
  · intro h
    apply Subtype.ext
    funext i j
    have row : ∑ k, (x.val i k - q.val i k)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h i (Finset.mem_univ _)
    have e : (x.val i j - q.val i j)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  rintro rfl
  simp [discrepancy]

theorem affine_row (q x : Projection I) (i : I) :
    ∑ j, (x.val i j - q.val i j)^2 =
      x.val i i + q.val i i - 2 * ∑ j, q.val i j * x.val i j := by
  calc
    _ = (∑ j, (x.val i j)^2) + (∑ j, (q.val i j)^2) -
        2 * ∑ j, q.val i j * x.val i j := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [row_square,row_square]

theorem exposed_affine (q : Projection I) : discrepancy q ∈ affine entry := by
  let G := entry (I := I)
  have he (i j : I) : G (i,j) ∈ affine G :=
    Submodule.subset_span (Or.inr (mem_range_self (i,j)))
  have one : (1 : Projection I → ℝ) ∈ affine G := Submodule.subset_span (Or.inl rfl)
  have e : discrepancy q =
      ∑ i, (G (i,i) + q.val i i • (1 : Projection I → ℝ) -
        (2:ℝ) • ∑ j, q.val i j • G (i,j)) := by
    funext x
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [affine_row]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,Finset.sum_apply,
      smul_eq_mul,mul_one]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    (affine G).sub_mem ((affine G).add_mem (he i i) ((affine G).smul_mem _ one))
      ((affine G).smul_mem _ (Submodule.sum_mem _ fun j _ => (affine G).smul_mem _ (he i j)))

end Projection
end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — recovery from a single product moment of projectors

Each projector is a symmetric idempotent array on a finite real coordinate
space. Rows and columns of the observed moment are words in that basis.
The measurable space is the one induced by the ambient Euclidean coordinates.
Every product appearing below is integrable for every probability measure.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter
universe v u

theorem integrable_products {Ω : Type u} [MeasurableSpace Ω] {J : Type v} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : J → Ω → ℝ}
    (hm : ∀ j, Measurable (G j)) (hb : ∀ x j, |G j x| ≤ 1) (a : Fin n → J) :
    Integrable (∏ i, G (a i)) μ := by
  have h : Measurable (∏ i, G (a i)) := by
    simp_rw [show (∏ i, G (a i)) = (fun x => ∏ i, G (a i) x) from
      funext fun x => Finset.prod_apply _ _ _]
    exact Finset.measurable_prod _ fun i _ => hm _
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' h.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, Finset.prod_apply, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)

namespace Projection
variable {I : Type v} [Fintype I] {s : Finset (Projection I)} {n : ℕ}

/-- Matrix of the order-`n` moment, with one projector shared by all slots. -/
def moment (μ : Measure (Projection I)) (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) ℝ :=
  Matrix.of fun a b => ∫ x, ∏ j, x.val (a j) (b j) ∂μ

theorem measurable_entry (a : I × I) : Measurable (entry a) :=
  (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp measurable_subtypeVal)

theorem admissible (μ : Measure (Projection I)) [IsProbabilityMeasure μ] (a : Fin n → I × I) :
    Integrable (∏ i, entry (a i)) μ :=
  integrable_products μ measurable_entry (fun x j => bounded x j.1 j.2) a

variable {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem read_entries (h : moment μ n = moment ν n) :
    Products entry (agreement μ ν) n := by
  intro a
  refine ⟨admissible μ a, admissible ν a, ?_⟩
  simp only [Finset.prod_apply]
  exact congrArg (fun M : Matrix (Fin n → I) (Fin n → I) ℝ =>
    M (fun i => (a i).1) (fun i => (a i).2)) h

/-- A bound on the first support suffices. The second law is arbitrary. -/
theorem recover (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (h : moment μ n = moment ν n) : μ = ν :=
  Law.unique (expansion I) (exposes I) exposed_affine support size (read_entries h)

end Projection
end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — coordinates for an actual algebraic tensor space

In a finite basis the tensor words and coordinate products are dual.
This makes the correspondence between tensor operators and their
matrices reversible, including the cases of no basis vectors or no slots.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Module
universe u v w z y
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} [Fintype I] {J : Type z} (e : Basis J K V)
  {W : Type y} [AddCommGroup W] [Module K W]

def letter (a : I → J) : Tensor K V I := word K (e ∘ a)

def coeff (a : I → J) : Tensor K V I →ₗ[K] K := product (fun i => e.coord (a i))

theorem coeff_same (a : I → J) : coeff e a (letter e a) = 1 := by
  classical
  rw [coeff,letter,product_word]
  simp [Basis.coord_apply]

theorem coeff_diff {a b : I → J} (h : a ≠ b) : coeff e a (letter e b) = 0 := by
  classical
  rw [coeff,letter,product_word]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Basis.coord_apply,hi])

theorem ext_letter {S T : Tensor K V I →ₗ[K] W}
    (h : ∀ a, S (letter e a) = T (letter e a)) : S = T := by
  have eq : S.compMultilinearMap (word K) = T.compMultilinearMap (word K) :=
    Basis.ext_multilinear (ιM := fun _ => J) (fun _ => e) h
  exact ext (MultilinearMap.congr_fun eq)

variable [DecidableEq I] [Fintype J]

def synthesize (f : (I → J) → W) : Tensor K V I →ₗ[K] W :=
  ∑ a, (coeff e a).smulRight (f a)

theorem synthesize_apply (f : (I → J) → W) (t : Tensor K V I) :
    synthesize e f t = ∑ a, coeff e a t • f a := by
  rw [synthesize, LinearMap.sum_apply]
  rfl

theorem synthesize_letter (f : (I → J) → W) (a : I → J) :
    synthesize e f (letter e a) = f a := by
  rw [synthesize_apply,Finset.sum_eq_single a]
  · rw [coeff_same,one_smul]
  · intro b _ hb
    rw [coeff_diff e hb,zero_smul]
  exact fun ha => (ha (Finset.mem_univ a)).elim

theorem expansion (t : Tensor K V I) : ∑ a, coeff e a t • letter e a = t := by
  have eq : synthesize e (letter e) = (LinearMap.id : Tensor K V I →ₗ[K] Tensor K V I) :=
    ext_letter e (synthesize_letter e (letter e))
  exact (synthesize_apply e (letter e) t).symm.trans (LinearMap.congr_fun eq t)

theorem coeff_ext {x y : Tensor K V I} (h : ∀ a, coeff e a x = coeff e a y) : x = y :=
  (expansion e x).symm.trans ((Finset.sum_congr rfl fun a _ => by rw [h a]).trans (expansion e y))

theorem coeff_sum (f : (I → J) → K) (b : I → J) :
    coeff e b (∑ a, f a • letter e a) = f b := by
  rw [map_sum, Finset.sum_eq_single b]
  · rw [map_smul,coeff_same,smul_eq_mul,mul_one]
  · intro a _ ha
    rw [map_smul,coeff_diff e (Ne.symm ha),smul_zero]
  exact fun ha => (ha (Finset.mem_univ b)).elim

omit [DecidableEq I] [Fintype J] in
def entries (T : Module.End K (Tensor K V I)) : Matrix (I → J) (I → J) K :=
  Matrix.of fun a b => coeff e a (T (letter e b))

def operator (M : Matrix (I → J) (I → J) K) : Module.End K (Tensor K V I) :=
  synthesize e fun b => ∑ a, M a b • letter e a

theorem entries_operator (M : Matrix (I → J) (I → J) K) :
    entries e (operator e M) = M := by
  apply Matrix.ext
  intro a b
  change coeff e a (operator e M (letter e b)) = M a b
  rw [operator,synthesize_letter]
  exact coeff_sum e (fun a => M a b) a

theorem operator_entries (T : Module.End K (Tensor K V I)) :
    operator e (entries e T) = T := by
  apply ext_letter e
  intro a
  rw [operator,synthesize_letter]
  exact expansion e (T (letter e a))

end Graviterra.TensorDetection
end

/-!
# Graviterra — the operator moment determines the projector law

For each symmetric idempotent array, form its linear action and tensor
that map. The expected operator is specified by its entries in the tensor
basis, with uniqueness against all endomorphisms. Consequently the recovery
result applies to an observation in the actual endomorphism space.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory Filter Module
universe v
variable {I : Type v} [Fintype I] {s : Finset (Projection I)} {n : ℕ}

def act (p : Projection I) : Module.End ℝ (I → ℝ) where
  toFun v i := ∑ j, p.val i j * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem act_basis (p : Projection I) (a b : I) :
    act p (Pi.basisFun ℝ I b) a = p.val a b := by
  classical
  change ∑ j, p.val a j * (Pi.basisFun ℝ I b) j = p.val a b
  rw [Finset.sum_eq_single b]
  · simp
  · exact fun j _ hj => by simp [hj]
  exact fun hb => (hb (Finset.mem_univ b)).elim

theorem act_idempotent (p : Projection I) (v : I → ℝ) :
    act p (act p v) = act p v := by
  funext i
  change ∑ j, p.val i j * (∑ k, p.val j k * v k) = ∑ k, p.val i k * v k
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul,p.property.2]

abbrev Space (I : Type v) (n : ℕ) := Tensor ℝ (I → ℝ) (Fin n)

def action (n : ℕ) (p : Projection I) : Module.End ℝ (Space I n) :=
  tensorMap (Fin n) (act p)

theorem action_idempotent (p : Projection I) (t : Space I n) :
    action n p (action n p t) = action n p t := by
  have eq : (action n p).comp (action n p) = action n p := by
    apply TensorDetection.ext
    intro x
    rw [LinearMap.comp_apply,action,tensorMap_word,tensorMap_word]
    exact congrArg (word ℝ) (funext fun i => act_idempotent p (x i))
  exact LinearMap.congr_fun eq t

theorem action_entries (p : Projection I) (a b : Fin n → I) :
    entries (Pi.basisFun ℝ I) (action n p) a b = ∏ j, p.val (a j) (b j) := by
  change coeff _ a (action n p (letter _ b)) = _
  rw [coeff,action,letter,tensorMap_word,product_word]
  simp only [Basis.coord_apply,Pi.basisFun_repr,Function.comp_apply,act_basis]

def expected (μ : Measure (Projection I)) (n : ℕ) : Module.End ℝ (Space I n) :=
  operator (Pi.basisFun ℝ I) (moment μ n)

theorem expected_entries (μ : Measure (Projection I)) (a b : Fin n → I) :
    entries (Pi.basisFun ℝ I) (expected μ n) a b =
      ∫ p, entries (Pi.basisFun ℝ I) (action n p) a b ∂μ := by
  rw [expected,entries_operator]
  simp_rw [action_entries]
  rfl

theorem expected_unique (μ : Measure (Projection I)) (T : Module.End ℝ (Space I n))
    (h : ∀ a b, entries (Pi.basisFun ℝ I) T a b =
      ∫ p, entries (Pi.basisFun ℝ I) (action n p) a b ∂μ) : T = expected μ n := by
  have eq : entries (Pi.basisFun ℝ I) T = entries (Pi.basisFun ℝ I) (expected μ n) :=
    Matrix.ext fun a b => (h a b).trans (expected_entries μ a b).symm
  rw [← operator_entries (Pi.basisFun ℝ I) T,eq,operator_entries]

theorem operator_recovery {μ ν : Measure (Projection I)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (h : expected μ n = expected ν n) : μ = ν := by
  apply recover support size
  rw [← entries_operator (Pi.basisFun ℝ I) (moment μ n),
    ← entries_operator (Pi.basisFun ℝ I) (moment ν n)]
  exact congrArg (entries (Pi.basisFun ℝ I)) h

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — atomic weights and integral operator moments

A full-measure finite set suffices for a finite-sum formula. The weights
are the actual singleton masses. No enumeration or irredundancy condition
is required for the integral identity.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter Set
universe u v

theorem integral_atoms {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset Ω}
    (h : ∀ᵐ x ∂μ, x ∈ s) (f : Ω → ℝ) :
    (∫ x, f x ∂μ) = ∑ a ∈ s, μ.real {a} * f a := by
  let g (a : Ω) : Ω → ℝ := ({a} : Set Ω).indicator (fun _ => f a)
  have eq : f =ᵐ[μ] fun x => ∑ a ∈ s, g a x := by
    refine h.mono ?_
    intro x hx
    change f x = ∑ a ∈ s, g a x
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [g]
    intro a _ ha
    simp [g,Ne.symm ha]
  have hi (a : Ω) : Integrable (g a) μ :=
    (integrable_const (f a)).indicator (measurableSet_singleton a)
  rw [integral_congr_ae eq,integral_finsetSum s (fun a _ => hi a)]
  exact Finset.sum_congr rfl fun a _ => integral_indicator_const (f a) (measurableSet_singleton a)

namespace Projection
variable {I : Type v} [Fintype I] {μ : Measure (Projection I)} [IsProbabilityMeasure μ]
  {s : Finset (Projection I)}

theorem expected_atomic (support : ∀ᵐ x ∂μ, x ∈ s) (n : ℕ) :
    expected μ n = ∑ x ∈ s, μ.real {x} • action n x := by
  refine (expected_unique μ _ ?_).symm
  intro a b
  rw [integral_atoms support]
  change coeff (Pi.basisFun ℝ I) a ((∑ x ∈ s, μ.real {x} • action n x)
    (letter (Pi.basisFun ℝ I) b)) = _
  rw [LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [LinearMap.smul_apply,map_smul]
  rfl

end Projection
end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — weighted finite mixtures as genuine measures

An indexed mixture may include zero masses. Dividing by a common total
lets the two sides of a signed relation define probability measures on
disjoint subsets of the latent parameter space.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Set Filter
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {J : Type v} {s : Finset J} {w : J → ℝ} {c : ℝ}

def mix (p : J → Ω) (s : Finset J) (w : J → ℝ) (c : ℝ) : Measure Ω :=
  ∑ j ∈ s, ENNReal.ofReal (w j / c) • Measure.dirac (p j)

omit [MeasurableSingletonClass Ω] in
theorem mix_prob (p : J → Ω) (nc : 0 < c) (nw : ∀ j ∈ s, 0 ≤ w j)
    (mass : ∑ j ∈ s, w j = c) : IsProbabilityMeasure (mix p s w c) := by
  constructor
  rw [mix,sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => div_nonneg (nw j hj) nc.le),
    ← Finset.sum_div,mass,div_self nc.ne',ENNReal.ofReal_one]

theorem mix_support (p : J → Ω) (s : Finset J) (w : J → ℝ) (c : ℝ) [DecidableEq Ω] :
    ∀ᵐ x ∂mix p s w c, x ∈ s.image p := by
  rw [mix,ae_finsetSum_measure_iff]
  intro j hj
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact Finset.mem_image_of_mem p hj

theorem mix_int (p : J → Ω) (nc : 0 < c) (nw : ∀ j ∈ s, 0 ≤ w j) (f : Ω → ℝ) :
    (∫ x, f x ∂mix p s w c) = (∑ j ∈ s, w j * f (p j)) / c := by
  rw [mix,integral_finsetSum_measure,Finset.sum_div]
  · refine Finset.sum_congr rfl ?_
    intro j hj
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (nw j hj) nc.le),
      smul_eq_mul,div_mul_eq_mul_div]
  intro j _
  exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — a dependence gives two probability laws

Normalize the positive and negative parts of a signed relation with
zero total. The two supports are disjoint and their combined size is
bounded by the number of points in the relation. A uniqueness theorem
at the preceding order will force both sizes to saturate this bound.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {J : Type v} [Fintype J]

theorem balance (p : J → Ω) (inj : Function.Injective p) (w : J → ℝ)
    (nz : ∃ i, w i ≠ 0) (zero : ∑ i, w i = 0) :
    ∃ (μ ν : Measure Ω) (s t : Finset Ω), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, x ∈ s) ∧ (∀ᵐ x ∂ν, x ∈ t) ∧ Disjoint s t ∧ μ ≠ ν ∧
      s.card + t.card ≤ Fintype.card J ∧
      (∀ x, x ∈ s ∨ x ∈ t ↔ ∃ j, p j = x) ∧
      ∀ f : Ω → ℝ, (∑ j, w j * f (p j)) = 0 → (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  classical
  let s := Finset.univ.filter (fun i => 0 < w i)
  have hp : ∀ i ∈ s, 0 < w i := fun i hi => (Finset.mem_filter.mp hi).2
  have hn : ∀ i ∈ sᶜ, 0 ≤ -w i := by
    intro i hi
    apply neg_nonneg.mpr
    exact le_of_not_gt fun h => Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  have n : s.Nonempty := by
    by_contra bad
    have hw (i : J) (_ : i ∈ Finset.univ) : w i ≤ 0 :=
      le_of_not_gt fun h => bad ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
    obtain ⟨i,hi⟩ := nz
    exact hi ((Finset.sum_eq_zero_iff_of_nonpos hw).mp zero i (Finset.mem_univ i))
  let c := ∑ i ∈ s, w i
  have nc : 0 < c := Finset.sum_pos hp n
  have sym (f : J → ℝ) (z : ∑ i, f i = 0) :
      ∑ i ∈ s, f i = ∑ i ∈ sᶜ, -f i := by
    rw [Finset.sum_neg_distrib,← add_eq_zero_iff_eq_neg,Finset.sum_add_sum_compl,z]
  let μ := mix p s w c
  let ν := mix p sᶜ (fun i => -w i) c
  have ha : ∀ᵐ x ∂μ, x ∈ s.image p := mix_support p s w c
  have hb : ∀ᵐ x ∂ν, x ∈ sᶜ.image p := mix_support p sᶜ _ c
  have dis : Disjoint (s.image p) (sᶜ.image p) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hy
    exact Finset.mem_compl.mp hj ((inj e).symm ▸ hi)
  have : IsProbabilityMeasure μ := mix_prob p nc (fun i hi => (hp i hi).le) rfl
  have : IsProbabilityMeasure ν := mix_prob p nc hn (sym w zero).symm
  refine ⟨μ,ν,_,_,inferInstance,inferInstance,ha,hb,dis,?_,?_,?_,?_⟩
  · intro eq
    rw [← eq] at hb
    obtain ⟨x,hx,hy⟩ := (ha.and hb).exists
    exact Finset.disjoint_left.mp dis hx hy
  · exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
      (Finset.card_add_card_compl s)
  · intro x
    rw [← Finset.mem_union,← Finset.image_union,
      show s ∪ sᶜ = Finset.univ from sup_compl_eq_top]
    simp
  intro f z
  change (∫ x, f x ∂mix p s w c) = ∫ x, f x ∂mix p sᶜ (fun i => -w i) c
  rw [mix_int p nc (fun i hi => (hp i hi).le),mix_int p nc hn,sym _ z]
  simp only [neg_mul]

end Graviterra.TensorDetection.Law
end

/-!
# Graviterra — tensor records commute with images and unions

All identities hold over arbitrary fields. In particular the image of the
tensor map is the full tensor power of the original image.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  (I : Type w) {W : Type z} [AddCommGroup W] [Module K W]
  (T : V →ₗ[K] W) (A : Submodule K V) (S R : Set (Submodule K V))

theorem map_power :
    (power I A).map (tensorMap I T) = power I (A.map T) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply power_le.mpr
    intro x hx
    rw [Submodule.mem_comap,tensorMap_word]
    exact word_mem (fun i => ⟨x i,hx i,rfl⟩)
  apply power_le.mpr
  intro y hy
  choose x hx e using fun i => (Submodule.mem_map.mp (hy i))
  refine ⟨word K x,word_mem hx,?_⟩
  rw [tensorMap_word]
  exact congrArg (word K) (funext e)

theorem tensorMap_range :
    LinearMap.range (tensorMap I T) = power I (LinearMap.range T) := by
  simpa only [power_top,Submodule.map_top] using map_power I T (⊤ : Submodule K V)

theorem map_record :
    (record I S).map (tensorMap I T) = record I ((fun A => A.map T) '' S) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (record_le.mpr ?_)) (record_le.mpr ?_)
  · intro B hB
    apply Submodule.map_le_iff_le_comap.mp
    rw [map_power]
    exact member I (mem_image_of_mem _ hB)
  rintro _ ⟨B,hB,rfl⟩
  rw [← map_power]
  exact Submodule.map_mono (member I hB)

theorem record_union :
    record I (S ∪ R) = record I S ⊔ record I R := by
  refine le_antisymm (record_le.mpr ?_) (sup_le ?_ ?_)
  · rintro B (h|h)
    · exact (member I h).trans le_sup_left
    exact (member I h).trans le_sup_right
  · exact record_le.mpr fun _ h => member I (Or.inl h)
  exact record_le.mpr fun _ h => member I (Or.inr h)

end Graviterra.TensorDetection
end

/-!
# Graviterra — lower moments and minimal finite supports

Equality at one order implies equality below it. Distinct measures
agreeing at order n cannot have a full set of size n. At the first
possible size n+1, every member of such a set has positive mass.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory Filter
universe v
variable {I : Type v} [Fintype I] {μ ν : Measure (Projection I)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s : Finset (Projection I)} {m n : ℕ}

theorem lower (eq : moment μ n = moment ν n) (le : m ≤ n) :
    moment μ m = moment ν m := by
  apply Matrix.ext
  intro a b
  have h := (read_entries eq).down agreement_one (expansion I) le (fun j => (a j,b j))
  have e := h.2.2
  simp only [Finset.prod_apply] at e
  exact e

theorem large_support (ne : μ ≠ ν) (eq : moment μ n = moment ν n)
    (hs : ∀ᵐ x ∂μ, x ∈ s) : n+1 ≤ s.card :=
  Nat.lt_of_not_ge fun le => ne (recover hs le eq)

theorem full_mass (ne : μ ≠ ν) (eq : moment μ n = moment ν n)
    (hs : ∀ᵐ x ∂μ, x ∈ s) (size : s.card = n+1) :
    ∀ x ∈ s, 0 < μ.real {x} := by
  classical
  intro x hx
  by_contra! zero
  have z : μ {x} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm zero measureReal_nonneg)
  have a : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]
    simpa using z
  have k : ∀ᵐ y ∂μ, y ∈ s.erase x := (a.and hs).mono fun _ h => Finset.mem_erase.mpr h
  exact (Finset.card_erase_lt_of_mem hx).not_ge (size.symm ▸ large_support ne eq k)

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — a rational curve of projectors

Fix any two distinct coordinate positions. Project onto the line
through the vector with coefficients 1 and t there, zero elsewhere.
Every product of n entries has one common denominator and numerator
a scalar multiple of a monomial of degree at most 2n.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open Function
universe v
variable {I : Type v} [DecidableEq I] [Fintype I] (u v : I)

def direction (t : ℝ) (i : I) := if i = u then 1 else if i = v then t else 0

variable {u v}

theorem length_sq (h : u ≠ v) (t : ℝ) :
    ∑ i, (direction u v t i)^2 = 1 + t^2 := by
  have eq (i : I) : (direction u v t i)^2 =
      (if i = u then (1 : ℝ) else 0) + (if i = v then t^2 else 0) := by
    by_cases hu : i = u
    · simp [direction,hu,h]
    by_cases hv : i = v <;> simp [direction,hu,hv,Ne.symm h]
  simp_rw [eq,Finset.sum_add_distrib]
  simp

theorem denom (t : ℝ) : 1 + t^2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)).ne'

def line (h : u ≠ v) (t : ℝ) : Projection I := by
  let d := direction u v t
  let c := 1 + t^2
  refine ⟨fun i j => d i * d j / c, fun i j => congrArg (· / c) (mul_comm (d i) (d j)),?_⟩
  intro i j
  have a (k : I) :
      d i * d k / c * (d k * d j / c) = (d i * d j / c / c) * (d k)^2 := by ring
  simp_rw [a,← Finset.mul_sum]
  have e : ∑ k, (d k)^2 = c := length_sq h t
  rw [e,div_mul_cancel₀ _ (show c ≠ 0 from denom t)]

theorem line_trace (h : u ≠ v) (t : ℝ) :
    (line h t).val u u + (line h t).val v v = 1 := by
  change direction u v t u * direction u v t u / (1 + t^2) +
    direction u v t v * direction u v t v / (1 + t^2) = 1
  simp only [direction,ite_true,ite_eq_right (Ne.symm h),one_pow,← add_div,← sq]
  exact div_self (denom t)

theorem line_injective (h : u ≠ v) : Injective (line h) := by
  have slope (t : ℝ) : (line h t).val u v / (line h t).val u u = t := by
    change (direction u v t u * direction u v t v / (1+t^2)) /
      (direction u v t u * direction u v t u / (1+t^2)) = t
    simp only [direction,ite_true,ite_eq_right (Ne.symm h),one_mul]
    field_simp [denom t]
  exact LeftInverse.injective (g := fun p : Projection I => p.val u v / p.val u u) slope

omit [Fintype I] in
theorem direction_monomial (u v i : I) :
    ∃ (c : ℝ) (k : ℕ), k ≤ 1 ∧ ∀ t, direction u v t i = c * t^k := by
  by_cases hu : i = u
  · exact ⟨1,0,by decide, fun t => by simp [direction,hu]⟩
  by_cases hv : i = v
  · exact ⟨1,1,by decide, fun t => by rw [direction,ite_eq_right hu,ite_eq_left hv,one_mul,pow_one]⟩
  exact ⟨0,0,by decide, fun t => by simp [direction,hu,hv]⟩

theorem line_monomial (h : u ≠ v) {n : ℕ} (a b : Fin n → I) :
    ∃ (c : ℝ) (k : ℕ), k ≤ 2*n ∧ ∀ t,
      (∏ j, (line h t).val (a j) (b j)) = c * (t^k / (1+t^2)^n) := by
  induction n with
  | zero => exact ⟨1,0,le_rfl,fun t => by simp⟩
  | succ n ih =>
    obtain ⟨c,k,hk,e⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    obtain ⟨d,r,hr,f⟩ := direction_monomial u v (a 0)
    obtain ⟨l,s,hs,g⟩ := direction_monomial u v (b 0)
    refine ⟨d*l*c,r+s+k,by omega,?_⟩
    intro t
    rw [Fin.prod_univ_succ,e]
    change (direction u v t (a 0) * direction u v t (b 0) / (1+t^2)) * _ = _
    rw [f,g,pow_add,pow_add,pow_succ]
    field_simp [denom t]
    ring

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — a signed dependence on any 2n+2 planar slopes

The compressed coordinate vector has length 2n+1. A linear dependence
therefore annihilates every order-n product. The trace on these lines is
one, so the same dependence has total coefficient zero.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open Module
universe v w
variable {I : Type v} [Fintype I] {J : Type w} [Fintype J] {u v : I} {n : ℕ}

theorem trace_zero (p : J → Projection I) (w : J → ℝ)
    (trace : ∀ j, (p j).val u u + (p j).val v v = 1)
    (h : ∀ a b : Fin n → I, ∑ i, w i * ∏ j, (p i).val (a j) (b j) = 0) :
    ∑ i, w i = 0 := by
  induction n with
  | zero => simpa using h Fin.elim0 Fin.elim0
  | succ n ih =>
    apply ih
    intro a b
    have hu := h (Fin.cons u a) (Fin.cons u b)
    have hv := h (Fin.cons v a) (Fin.cons v b)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] at hu hv
    have eq := congrArg₂ HAdd.hAdd hu hv
    rw [zero_add,← Finset.sum_add_distrib] at eq
    simp_rw [← mul_add,← add_mul,trace,one_mul] at eq
    exact eq

theorem relation [DecidableEq I] (h : u ≠ v) (t : J → ℝ) (large : 2*n+1 < Fintype.card J) :
    ∃ w : J → ℝ, (∃ i, w i ≠ 0) ∧ (∑ i, w i) = 0 ∧
      ∀ a b : Fin n → I, ∑ i, w i * ∏ j, (line h (t i)).val (a j) (b j) = 0 := by
  let F : J → Fin (2*n+1) → ℝ := fun i k => (t i)^k.val / (1+(t i)^2)^n
  have bad : ¬ LinearIndependent ℝ F := by
    intro good
    have small := good.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at small
    exact large.not_ge small
  obtain ⟨w,eq,nz⟩ := Fintype.not_linearIndependent_iff.mp bad
  have annihilate (a b : Fin n → I) :
      ∑ i, w i * ∏ j, (line h (t i)).val (a j) (b j) = 0 := by
    obtain ⟨c,k,hk,e⟩ := line_monomial h a b
    let r : Fin (2*n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have z : ∑ i, w i * ((t i)^k / (1+(t i)^2)^n) = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] using congrFun eq r
    simp_rw [e]
    calc
      _ = c * ∑ i, w i * ((t i)^k / (1+(t i)^2)^n) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [z,mul_zero]
  exact ⟨w,nz,trace_zero (fun i => line h (t i)) w
    (fun i => line_trace h (t i)) annihilate,annihilate⟩

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — sharpness for any prescribed set of planar slopes

Any 2m distinct finite slopes in a coordinate plane can be partitioned
into the supports of two distinct positive m-atom laws agreeing at
precisely the orders below m. The proof uses dimension and uniqueness
instead of equal spacing or a Fourier calculation.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory
universe v w
variable {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  {u v : I} {n : ℕ}

theorem prescribed (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) :
    ∃ (μ ν : Measure (Projection I)) (s r : Finset (Projection I)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ᵐ x ∂μ, x ∈ s) ∧ (∀ᵐ x ∂ν, x ∈ r) ∧
      (∀ x ∈ s, 0 < μ.real {x}) ∧ (∀ x ∈ r, 0 < ν.real {x}) ∧
      s.card = n+1 ∧ r.card = n+1 ∧ Disjoint s r ∧
      (∀ x, x ∈ s ∨ x ∈ r ↔ ∃ j, line h (t j) = x) ∧
      (∀ k, moment μ k = moment ν k ↔ k ≤ n) := by
  obtain ⟨w,nz,zero,rel⟩ := relation (n := n) h t (by omega)
  obtain ⟨μ,ν,s,r,pm,pn,hs,hr,dis,ne,bound,cover,int⟩ :=
    balance (fun j => line h (t j)) ((line_injective h).comp inj) w nz zero
  have := pm
  have := pn
  have eq : moment μ n = moment ν n :=
    Matrix.ext fun a b => int (fun p => ∏ j, p.val (a j) (b j)) (rel a b)
  have a := large_support ne eq hs
  have b := large_support (Ne.symm ne) eq.symm hr
  have es : s.card = n+1 := by omega
  have er : r.card = n+1 := by omega
  refine ⟨μ,ν,s,r,pm,pn,ne,hs,hr,full_mass ne eq hs es,
    full_mass (Ne.symm ne) eq.symm hr er,es,er,dis,cover,?_⟩
  intro k
  refine ⟨?_,lower eq⟩
  intro ek
  have := large_support ne ek hs
  omega

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — range of a positive mixture of orthogonal projections

Use the tensor coordinates as an orthonormal basis. A functional annihilating
the mixture is represented by a vector killed by every summand. Separation
then gives equality of the two ranges without an assumption of commutation.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Module
universe w v z y
variable {V : Type v} [AddCommGroup V] [Module ℝ V] {I : Type w}
  [Fintype I] [DecidableEq I] {J : Type z} [Fintype J] (e : Basis J ℝ V)
  {L : Type y}

def mirror (x : Tensor ℝ V I) : Tensor ℝ V I →ₗ[ℝ] ℝ :=
  synthesize e (fun a => coeff e a x)

theorem represent (f : Tensor ℝ V I →ₗ[ℝ] ℝ) :
    ∃ x, mirror e x = f := by
  refine ⟨∑ a, f (letter e a) • letter e a, ext_letter e ?_⟩
  intro b
  rw [mirror,synthesize_letter]
  exact coeff_sum e (fun a => f (letter e a)) b

theorem square (x : Tensor ℝ V I) : mirror e x x = ∑ a, (coeff e a x)^2 := by
  rw [mirror,synthesize_apply]
  simp only [smul_eq_mul,sq]

theorem definite {x : Tensor ℝ V I} (h : mirror e x x = 0) : x = 0 := by
  rw [square] at h
  apply coeff_ext e
  intro a
  rw [map_zero]
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h a (Finset.mem_univ _))

structure Orthogonal (T : Module.End ℝ (Tensor ℝ V I)) : Prop where
  symm : ∀ a b, entries e T a b = entries e T b a
  idem : ∀ x, T (T x) = T x

variable {e} {T : Module.End ℝ (Tensor ℝ V I)}

theorem Orthogonal.transpose (h : Orthogonal e T) (x y : Tensor ℝ V I) :
    mirror e x (T y) = mirror e (T x) y := by
  suffices eq : (mirror e x).comp T = mirror e (T x) from LinearMap.congr_fun eq y
  apply ext_letter e
  intro b
  rw [LinearMap.comp_apply,mirror,mirror,synthesize_letter,synthesize_apply]
  have htx := congrArg T (expansion e x)
  rw [← htx,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  exact congrArg (fun c => coeff e a x * c) (h.symm a b)

theorem Orthogonal.energy (h : Orthogonal e T) (x : Tensor ℝ V I) :
    mirror e x (T x) = mirror e (T x) (T x) := by
  exact (congrArg (mirror e x) (h.idem x)).symm.trans (h.transpose x (T x))

variable {s : Finset L} {w : L → ℝ} {A : L → Module.End ℝ (Tensor ℝ V I)}

theorem positive_zero (h : ∀ i ∈ s, Orthogonal e (A i)) (pos : ∀ i ∈ s, 0 < w i)
    (x : Tensor ℝ V I) (u : mirror e x ((∑ i ∈ s, w i • A i) x) = 0) :
    ∀ i ∈ s, A i x = 0 := by
  have eq : ∑ i ∈ s, w i * mirror e (A i x) (A i x) = 0 := by
    rw [LinearMap.sum_apply,map_sum] at u
    refine (Finset.sum_congr rfl ?_).trans u
    intro i hi
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,(h i hi).energy]
  have nn : ∀ i ∈ s, 0 ≤ w i * mirror e (A i x) (A i x) :=
    fun i hi => mul_nonneg (pos i hi).le (by
      rw [square]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i hi
  exact definite e (eq_zero_of_ne_zero_of_mul_left_eq_zero (pos i hi).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg nn).mp eq i hi))

theorem positive_kernel (h : ∀ i ∈ s, Orthogonal e (A i)) (pos : ∀ i ∈ s, 0 < w i)
    (x : Tensor ℝ V I) : (∑ i ∈ s, w i • A i) x = 0 ↔ ∀ i ∈ s, A i x = 0 := by
  constructor
  · exact fun z => positive_zero h pos x (by rw [z,map_zero])
  intro z
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [LinearMap.smul_apply,z i hi,smul_zero]

theorem positive_range (h : ∀ i ∈ s, Orthogonal e (A i)) (pos : ∀ i ∈ s, 0 < w i) :
    LinearMap.range (∑ i ∈ s, w i • A i) = ⨆ i ∈ s, LinearMap.range (A i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem_biSup fun i _ =>
      Submodule.smul_mem _ _ (LinearMap.mem_range_self _ x)
  refine iSup₂_le fun i hi => ?_
  by_contra bad
  obtain ⟨z,⟨y,rfl⟩,f,hf,eq⟩ := separate bad
  obtain ⟨x,rfl⟩ := represent e f
  have u : mirror e x ((∑ i ∈ s, w i • A i) x) = 0 :=
    hf (LinearMap.mem_range_self _ _)
  have zi := positive_zero h pos x u i hi
  rw [(h i hi).transpose,zi,mirror,synthesize_apply] at eq
  exact zero_ne_one (by simpa only [map_zero,smul_zero,Finset.sum_const_zero] using eq)

end Graviterra.TensorDetection
end

/-!
# Graviterra — two kinds of recovery from one operator

At sufficiently high order, the image of a positive atomic moment
recovers exactly the maximal image subspaces. The operator itself
retains all the masses and all the atoms, even nested ones. The first
threshold counts maximal members and the second counts all atoms.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory Filter Set
universe v
variable {I : Type v} [Fintype I] {μ ν : Measure (Projection I)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s t : Finset (Projection I)} {n : ℕ}

def spaces (s : Finset (Projection I)) : Set (Submodule ℝ (I → ℝ)) :=
  (fun p => LinearMap.range (act p)) '' (s : Set (Projection I))

theorem orthogonal (n : ℕ) (p : Projection I) :
    Orthogonal (Pi.basisFun ℝ I) (action n p) := by
  refine ⟨?_, action_idempotent p⟩
  intro a b
  rw [action_entries,action_entries]
  exact Finset.prod_congr rfl fun _ _ => p.property.1 _ _

theorem weighted_range (w : Projection I → ℝ) (pos : ∀ p ∈ s, 0 < w p) (n : ℕ) :
    LinearMap.range (∑ x ∈ s, w x • action n x) = record (Fin n) (spaces s) := by
  rw [positive_range (fun p _ => orthogonal n p) pos]
  simp_rw [action,tensorMap_range]
  refine le_antisymm (iSup₂_le fun p hp => ?_) (record_le.mpr ?_)
  · exact member _ (mem_image_of_mem _ hp)
  rintro _ ⟨p,hp,rfl⟩
  exact le_iSup₂_of_le p hp le_rfl

structure Atomic (μ : Measure (Projection I)) (s : Finset (Projection I)) : Prop where
  support : ∀ᵐ x ∂μ, x ∈ s
  positive : ∀ x ∈ s, 0 < μ.real {x}

theorem Atomic.range (h : Atomic μ s) (n : ℕ) :
    LinearMap.range (expected μ n) = record (Fin n) (spaces s) := by
  rw [expected_atomic h.support]
  exact weighted_range _ h.positive n

theorem Atomic.based (h : Atomic μ s) : Based (spaces s) := by
  obtain ⟨x,hx⟩ := h.support.exists
  exact TensorDetection.based (s.finite_toSet.image _) ⟨_,x,hx,rfl⟩

theorem image_classification (h : Atomic μ s) (k : Atomic ν t)
    (hs : (peaks (spaces s)).ncard ≤ n) (ht : (peaks (spaces t)).ncard ≤ n) :
    LinearMap.range (expected μ n) = LinearMap.range (expected ν n) ↔
      peaks (spaces s) = peaks (spaces t) := by
  rw [h.range,k.range]
  exact degree_eq h.based k.based hs ht

theorem two_recoveries (h : Atomic μ s) (hs : s.card ≤ n) :
    (∀ C : Submodule ℝ (I → ℝ), power (Fin n) C ≤ LinearMap.range (expected μ n) ↔
      ∃ p ∈ s, C ≤ LinearMap.range (act p)) ∧
    (∀ ν : Measure (Projection I), IsProbabilityMeasure ν → expected μ n = expected ν n → μ = ν) := by
  refine ⟨?_,fun ν _ => operator_recovery h.support hs⟩
  intro C
  have size : (peaks (spaces s)).ncard ≤ n := by
    have f : (spaces s).Finite := s.finite_toSet.image _
    exact (ncard_le_ncard peaks_sub f).trans
      ((ncard_image_le (f := fun p => LinearMap.range (act p)) s.finite_toSet).trans
        (by simpa using hs))
  rw [h.range,TensorDetection.recover h.based size]
  exact ⟨fun ⟨_,⟨p,hp,rfl⟩,le⟩ => ⟨p,hp,le⟩,fun ⟨p,hp,le⟩ => ⟨_,⟨p,hp,rfl⟩,le⟩⟩

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — exact order for operator observations in dimension at least two

At order m an m-atomic projector law is determined against all probability
laws. Every smaller order can fail even against another m-atomic law.
This theorem uses the endomorphisms of the actual algebraic tensor powers.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory
universe v
variable {I : Type v} [Fintype I] {m k : ℕ}

theorem expected_iff (μ ν : Measure (Projection I)) (n : ℕ) :
    expected μ n = expected ν n ↔ moment μ n = moment ν n := by
  constructor
  · intro h
    rw [expected,expected] at h
    simpa only [entries_operator] using congrArg (entries (Pi.basisFun ℝ I)) h
  exact fun h => congrArg (operator (Pi.basisFun ℝ I)) h

theorem paired [Nontrivial I] (hm : 0 < m) :
    ∃ (μ ν : Measure (Projection I)) (s t : Finset (Projection I)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      Atomic μ s ∧ Atomic ν t ∧ s.card = m ∧ t.card = m ∧ Disjoint s t ∧
      (∀ n, expected μ n = expected ν n ↔ n < m) := by
  classical
  obtain ⟨u,v,h⟩ := exists_pair_ne I
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let a : Fin (2*(r+1)) → ℝ := fun i => (i.val : ℝ)
  have inj : Function.Injective a := fun _ _ e => Fin.ext (Nat.cast_injective e)
  obtain ⟨μ,ν,s,t,pm,pn,ne,hs,ht,ps,pt,es,et,dis,_,eq⟩ :=
    prescribed (n := r) h a inj (Fintype.card_fin _)
  refine ⟨μ,ν,s,t,pm,pn,ne,⟨hs,ps⟩,⟨ht,pt⟩,es,et,dis,?_⟩
  exact fun n => (expected_iff μ ν n).trans ((eq n).trans Nat.lt_succ_iff.symm)

def Determines (I : Type v) [Fintype I] (m k : ℕ) : Prop :=
  ∀ (μ ν : Measure (Projection I)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Finset (Projection I)), (∀ᵐ x ∂μ, x ∈ s) → s.card ≤ m →
      expected μ k = expected ν k → μ = ν

theorem optimal (I : Type v) [Fintype I] [Nontrivial I] (hm : 0 < m) :
    Determines I m k ↔ m ≤ k := by
  constructor
  · intro unique
    by_contra! bad
    obtain ⟨μ,ν,s,t,pm,pn,ne,hs,_,es,_,_,eq⟩ := paired (I := I) hm
    exact ne (@unique μ ν pm pn s hs.support es.le ((eq k).mpr bad))
  intro le μ ν _ _ s hs size
  exact operator_recovery hs (size.trans le)

end Graviterra.TensorDetection.Law.Projection
end

/-!
# Graviterra — exact threshold for the coordinate hyperplanes

In every field, a basis word using fewer slots than basis vectors
omits a letter. The full span therefore passes every smaller degree.
At the number of basis vectors, the whole space fails the test.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set Function Module
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} [Fintype I] {J : Type z} (e : Basis J K V)

def wall (j : J) := LinearMap.ker (e.coord j)
def walls := range (wall e)

theorem wall_mem (i j : J) : e i ∈ wall e j ↔ i ≠ j := by
  change e.coord j (e i) = 0 ↔ i ≠ j
  classical
  by_cases eq : i = j
  · simp [eq]
  simp [Basis.coord_apply,Basis.repr_self,eq,Ne.symm eq]

theorem wall_le {i j : J} (h : wall e i ≤ wall e j) : i = j := by
  by_contra ne
  exact ((wall_mem e j j).mp (h ((wall_mem e j i).mpr (Ne.symm ne)))) rfl

theorem wall_injective : Injective (wall e) := fun _ _ h => wall_le e h.le

theorem peaks_walls : peaks (walls e) = walls e := by
  refine Subset.antisymm peaks_sub ?_
  rintro _ ⟨i,rfl⟩
  refine ⟨mem_range_self i,?_⟩
  rintro _ ⟨j,rfl⟩ le
  rw [wall_le e le]

variable [Fintype J]

theorem walls_size : (peaks (walls e)).ncard = Fintype.card J := by
  rw [peaks_walls,walls,ncard_range_of_injective (wall_injective e),Nat.card_eq_fintype_card]

theorem walls_full (h : Fintype.card I < Fintype.card J) :
    record I (walls e) = ⊤ := by
  let P := record I (walls e)
  have vanish : P.mkQ.compMultilinearMap (word K) = 0 := by
    apply Basis.ext_multilinear (ιM := fun _ => J) (fun _ => e)
    intro v
    have bad : ¬ Surjective v := fun hv => h.not_ge (Fintype.card_le_of_surjective v hv)
    obtain ⟨j,hj⟩ := not_forall.mp bad
    change P.mkQ (word K (fun i => e (v i))) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact member I (show wall e j ∈ walls e from mem_range_self j)
      (word_mem (fun i => (wall_mem e _ _).mpr fun eq => hj ⟨i,eq⟩))
  rw [← power_top I]
  apply le_antisymm
  · rw [power_top]
    exact le_top
  apply power_le.mpr
  intro x _
  exact (Submodule.Quotient.mk_eq_zero P).mp (MultilinearMap.congr_fun vanish x)

theorem walls_proper [Nonempty J] (h : Fintype.card J ≤ Fintype.card I) :
    record I (walls e) ≠ ⊤ := by
  intro eq
  have hf : (walls e).Finite := finite_range _
  have ne : (walls e).Nonempty := range_nonempty _
  have le : (walls e).ncard ≤ Fintype.card I := by
    rw [← peaks_walls,walls_size]
    exact h
  have a : power I (⊤ : Submodule K V) ≤ record I (walls e) := by rw [eq]; exact le_top
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (detect hf ne le).mp a
  exact (wall_mem e j j).mp (hj Submodule.mem_top) rfl

theorem sharp [Nonempty J] : record I (walls e) = ⊤ ↔ Fintype.card I < Fintype.card J :=
  ⟨fun eq => lt_of_not_ge fun le => walls_proper e le eq,walls_full e⟩

end Graviterra.TensorDetection
end

/-!
# Graviterra — two different maximal antichains with every lower degree equal

The change of basis uses addition and subtraction alone, so the example
also works in characteristic two. Both families have exactly m maximal
members. They differ first at degree m.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set Function Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {J : Type w} (e : Basis J K V)

def twist (f : V →ₗ[K] K) (v : V) (h : f v = 0) : V ≃ₗ[K] V where
  toFun x := x + f x • v
  invFun x := x - f x • v
  map_add' x y := by rw [map_add,add_smul,add_add_add_comm]
  map_smul' a x := by rw [map_smul,smul_add,smul_assoc]; rfl
  left_inv x := by
    dsimp only
    rw [map_add,map_smul,h,smul_zero,add_zero,add_sub_cancel_right]
  right_inv x := by
    dsimp only
    rw [map_sub,map_smul,h,smul_zero,sub_zero,sub_add_cancel]

theorem different {p q : J} (ne : p ≠ q) :
    ∃ d : Basis J K V, walls d ≠ walls e := by
  have h : e.coord p (e q) = 0 := (wall_mem e q p).mpr ne.symm
  let d := e.map (twist (e.coord p) (e q) h)
  have a : d q = e q := by
    change e q + e.coord p (e q) • e q = e q
    rw [h,zero_smul,add_zero]
  have b : d p = e p + e q := by
    change e p + e.coord p (e p) • e q = _
    simp
  refine ⟨d,?_⟩
  intro eq
  obtain ⟨j,hj⟩ := eq.subset (show wall d q ∈ walls d from mem_range_self _)
  have r : q = j := by
    by_contra bad
    have wrong := (wall_mem e q j).mpr bad
    rw [hj,← a] at wrong
    exact (wall_mem d q q).mp wrong rfl
  subst j
  have mem := (wall_mem d p q).mpr ne
  rw [← hj,b] at mem
  change e.coord q (e p + e q) = 0 at mem
  have z : e.coord q (e p) = 0 := (wall_mem e p q).mpr ne
  rw [map_add,z,zero_add] at mem
  exact (wall_mem e q q).mp mem rfl

theorem two_families (K : Type u) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    ∃ S T : Set (Submodule K (Fin m → K)), S.Finite ∧ T.Finite ∧
      peaks S = S ∧ peaks T = T ∧ S.ncard = m ∧ T.ncard = m ∧ S ≠ T ∧
      (∀ n : ℕ, n < m → record (Fin n) S = record (Fin n) T) ∧
      record (Fin m) S ≠ record (Fin m) T := by
  let e := Pi.basisFun K (Fin m)
  let p : Fin m := ⟨0,by omega⟩
  let q : Fin m := ⟨1,by omega⟩
  have ne : p ≠ q := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨d,h⟩ := different e ne
  have fin (b : Basis (Fin m) K (Fin m → K)) : (walls b).Finite := finite_range _
  have size (b : Basis (Fin m) K (Fin m → K)) : (peaks (walls b)).ncard = m :=
    (walls_size b).trans (Fintype.card_fin _)
  have base (b : Basis (Fin m) K (Fin m → K)) : Based (walls b) :=
    based (fin b) ⟨wall b p,mem_range_self _⟩
  refine ⟨walls d,walls e,fin d,fin e,peaks_walls d,peaks_walls e,?_,?_,h,?_,?_⟩
  · rw [← peaks_walls,size]
  · rw [← peaks_walls,size]
  · intro n hn
    have l : Fintype.card (Fin n) < Fintype.card (Fin m) := by simpa using hn
    rw [walls_full d l,walls_full e l]
  intro k
  have r := (degree_eq (base d) (base e) (size d).le (size e).le).mp k
  rw [peaks_walls,peaks_walls] at r
  exact h r

end Graviterra.TensorDetection
end

/-!
# Graviterra · Observation formulas for the paper

The formulas use the same Bochner integral and real normed-space
instances as the definition of the moment above.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open Set MeasureTheory
universe u v w
variable {Ω : Type u} {J : Type v} {A : Type w} {n : ℕ}
  {G : J → Ω → ℝ} {H : A → Ω → ℝ} {P : Submodule ℝ (Ω → ℝ)}

/-- Product observations transfer to any linear combinations of the probes. -/
theorem Products.transfer (a : Products G P n)
    (span : ∀ i, H i ∈ Submodule.span ℝ (range G)) : Products H P n := by
  induction n generalizing P with
  | zero => intro v; simpa using a Fin.elim0
  | succ n ih =>
    apply products_succ.mpr
    intro i b
    have le : Submodule.span ℝ (range G) ≤ residual P (∏ j, H (b j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have t : Products G (residual P (G j)) n := by
        intro v
        change (∏ k, G (v k)) * G j ∈ P
        rw [mul_comm]
        exact products_succ.mp a j v
      change G j * (∏ k, H (b k)) ∈ P
      rw [mul_comm]
      exact ih t b
    exact le (span i)

namespace Projection
variable {I : Type*} [Fintype I]

def quad (v : I → ℝ) : Projection I → ℝ :=
  ∑ i, ∑ j, (v i * v j) • entry (i,j)

abbrev Setting (I : Type*) [Fintype I] := {v : I → ℝ // ∑ i, v i ^ 2 = 1}

def response (v : Setting I) := quad v.val

theorem quad_span (v : I → ℝ) :
    quad v ∈ Submodule.span ℝ (range (entry (I := I))) :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (i,j)))

theorem scaled (v : I → ℝ) :
    quad v ∈ Submodule.span ℝ (range (response (I := I))) := by
  let r := Real.sqrt (∑ i, v i^2)
  have sq : r^2 = ∑ i, v i^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases z : r = 0
  · rw [z,zero_pow (by decide)] at sq
    have zero : v = 0 := funext fun i => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sq.symm i (Finset.mem_univ i))
    simp [zero,quad]
  have norm : ∑ i, (v i / r)^2 = 1 := by
    simp_rw [div_pow,← Finset.sum_div]
    rw [← sq,div_self (pow_ne_zero _ z)]
  let w : Setting I := ⟨fun i => v i / r,norm⟩
  have eq : quad v = (r^2) • response w := by
    simp only [quad,response,w,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun a : ℝ => a • entry (i,j)) (by field_simp)
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

theorem polar (a : I × I) :
    entry a ∈ Submodule.span ℝ (range (response (I := I))) := by
  classical
  obtain ⟨i,j⟩ := a
  let b := fun i j : I => if j = i then (1:ℝ) else 0
  have eq : entry (i,j) = (1/2:ℝ) • (quad (b i + b j) - quad (b i) - quad (b j)) := by
    funext p
    simp [quad,entry,b,Finset.sum_apply,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite]
    rw [p.property.1 j i]
    ring
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (scaled _) (scaled _)) (scaled _))

theorem observation {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) :
    moment μ n = moment ν n ↔ ∀ v : Fin n → Setting I,
      (∫ p, ∏ j, response (v j) p ∂μ) = ∫ p, ∏ j, response (v j) p ∂ν := by
  have transfer {ρ σ : Measure (Projection I)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
      (h : moment ρ n = moment σ n) : Products response (agreement ρ σ) n :=
    (read_entries h).transfer (fun v => quad_span v.val)
  constructor
  · intro h v
    simpa only [Finset.prod_apply] using (transfer h v).2.2
  intro h
  have obs : Products response (agreement μ ν) n :=
    fun v => ⟨(transfer (ρ := μ) rfl v).1,(transfer (ρ := ν) rfl v).1,
      by simpa only [Finset.prod_apply] using h v⟩
  ext a b
  simpa only [moment,Matrix.of_apply,Finset.prod_apply,entry] using
    (obs.transfer polar (fun i => (a i,b i))).2.2


theorem quad_act (v : I → ℝ) (p : Projection I) :
    quad v p = ∑ i, v i * act p v i := by
  simp only [quad,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry]
  refine Finset.sum_congr rfl ?_
  intro i _
  change _ = v i * ∑ j, p.val i j * v j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem response_sq (v : Setting I) (p : Projection I) :
    response v p = ∑ i, (act p v.val i)^2 := by
  let y := act p v.val
  rw [response,quad_act]
  symm
  calc
    _ = ∑ i, ∑ j, p.val i j * v.val j * y i := by
      simp_rw [← Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => sq _
    _ = ∑ i, v.val i * act p y i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = v.val i * ∑ j, p.val i j * y j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [p.property.1 j i]; ring
    _ = _ := by rw [act_idempotent]

theorem response_bounds (v : Setting I) (p : Projection I) :
    0 ≤ response v p ∧ response v p ≤ 1 := by
  refine ⟨(response_sq v p).symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have h : 0 ≤ ∑ i, (v.val i - act p v.val i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib, mul_assoc,← Finset.mul_sum,
    v.property,← response_sq,← quad_act] at h
  change 0 ≤ 1 - 2 * response v p + response v p at h
  linarith

theorem massFormula [DecidableEq (Projection I)]
    {μ : Measure (Projection I)} [IsProbabilityMeasure μ]
    {s : Finset (Projection I)} (sup : ∀ᵐ p ∂μ, p ∈ s) (q : Projection I) (hq : q ∈ s) :
    0 < (∏ x ∈ s.erase q, discrepancy x q) ∧
    μ.real {q} = (∫ p, ∏ x ∈ s.erase q, discrepancy x p ∂μ) /
      (∏ x ∈ s.erase q, discrepancy x q) := by
  have pos : 0 < ∏ x ∈ s.erase q, discrepancy x q :=
    Finset.prod_pos fun x hx =>
      lt_of_le_of_ne ((exposes I).nonneg x q)
        (Ne.symm (((exposes I).vanishes x q).not.mpr ((Finset.mem_erase.mp hx).1.symm)))
  refine ⟨pos,?_⟩
  rw [eq_div_iff pos.ne',integral_atoms sup,Finset.sum_eq_single_of_mem q hq]
  intro p hp hn
  rw [Finset.prod_eq_zero (f := fun x => discrepancy x p) (Finset.mem_erase.mpr ⟨hn,hp⟩)
    ((exposes I).vanishes p p |>.mpr rfl),mul_zero]

theorem mismatch (q p : Projection I) (diag : ∀ i j, i ≠ j → q.val i j = 0) :
    discrepancy q p = ∑ i, if q.val i i = 1 then 1 - p.val i i else p.val i i := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  have d : q.val i i * q.val i i = q.val i i := by
    have h := q.property.2 i i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [diag i j hj.symm,zero_mul])] at h
    exact h
  rw [affine_row,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by rw [diag i j hj.symm,zero_mul])]
  have alt : q.val i i = 0 ∨ q.val i i = 1 :=
    or_iff_not_imp_left.mpr fun ne => mul_left_cancel₀ ne (d.trans (mul_one _).symm)
  rcases alt with e|e <;> simp [e]; ring

end Projection
end Graviterra.TensorDetection.Law
end
