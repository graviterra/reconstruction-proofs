module

public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part14
public import TetraStereo.Gaussian.Part15
public import TetraStereo.Gaussian.Part22

@[expose] public section

section ScalarCopiesEncode

/-!
# Graviterra — refining the common Gaussian components

A surjection of finite index sets allocates a nonempty group of
coordinates to each original component. Its encoding is bijective
onto the same set of arrays for every such allocation.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable

variable {I E : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

structure Allocation (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
    (p : E → I) where
  charts : ∀ i, Chart (model I u hu) {e // p e = i}

namespace Allocation
local notation "B" => broadcast u hu
local notation "W" => V I u hu

variable {p : E → I} (a : Allocation u hu p)

theorem exists_of_surjective [Module ℚ W] [Fintype E] (h : Surjective p) :
    Nonempty (Allocation u hu p) := by
  classical
  exact ⟨⟨fun i => Classical.choice (FiniteCopies.charts _ _ ((h i).elim fun e he => ⟨⟨e,he⟩⟩))⟩⟩

def encode (x : W) (e : E) : W := (a.charts (p e)).out (B (p e) x) ⟨e,rfl⟩

theorem fibre (x : W) (i : I) (e : {e // p e = i}) :
    a.encode x e = (a.charts i).out (B i x) e := by
  rcases e with ⟨e,rfl⟩
  rfl

theorem inj [DecidableEq I] : Injective a.encode := by
  intro x y h
  apply ext_broadcast u hu
  intro i
  apply (a.charts i).bij.1
  funext e
  rw [← a.fibre,← a.fibre,h]

theorem fixed (x : W) (e : E) (i : I) : B i (a.encode x e) = a.encode x e := by
  unfold encode
  rw [← (a.charts _).natural _ (broadcast_graph u hu i),broadcast_twice]

theorem onto_fixed [DecidableEq I] (z : E → W)
    (h : ∀ e i, B i (z e) = z e) : ∃ x, a.encode x = z := by
  choose f hf using fun i => (a.charts i).bij.2 (fun e => z e)
  have hfix (i) : B i (f i) = f i := by
    apply (a.charts i).bij.1
    funext e
    rw [(a.charts i).natural _ (broadcast_graph u hu i),hf]
    exact h e i
  obtain ⟨x,hx⟩ := assemble u hu f hfix
  refine ⟨x,funext fun e => ?_⟩
  unfold encode
  rw [hx,hf]

theorem intertwine {C : Type} {c : I → C} {A : C → W → W} {X : W → W}
    (ha : ∀ b, (ambient (model I u hu)).alg.has (ScalarTerms.graph (A b)))
    (hx : ∀ i x, B i (X x) = A (c i) (B i x)) (x : W) (e : E) :
    a.encode (X x) e = A (c (p e)) (a.encode x e) := by
  unfold encode
  rw [hx,(a.charts _).natural _ (ha _)]

theorem reads {n : ℕ} [Module ℚ (V (Copies n) u hu)]
    {p : E → Copies n} (b : Allocation u hu p)
    {J : Type} [Fintype J] {P : Set (J → V (Copies n) u hu)}
    (hp : (shared n u hu).has P) (v : J → V (Copies n) u hu) :
    v ∈ P ↔ ∀ e, (fun j => b.encode (v j) e) ∈ P := by
  rw [all_components u hu n hp v]
  have h := (raw n u hu).inside hp
  refine ⟨fun a e => ((b.charts (p e)).read h _).mp (a (p e)) ⟨e,rfl⟩,?_⟩
  intro a i
  apply ((b.charts i).read h _).mpr
  rintro ⟨e,rfl⟩
  exact a e

#print axioms exists_of_surjective
#print axioms inj
#print axioms fixed
#print axioms onto_fixed
#print axioms intertwine
#print axioms reads

end Allocation
end Graviterra.Gaussian.Cycle
end

end ScalarCopiesEncode

section ScalarCopiesSupport

/-!
# Graviterra — reallocation by support alone

Suppose each component evolves by a member of a fixed family of
arithmetic actions on the broadcast space. Equal supports suffice for
a rational conjugacy fixing every shared predicate. No compatibility
with ranks on the expanded diagrams is required.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {n : ℕ} {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  [Module ℚ (V (Copies n) u hu)]
local notation "B" => broadcast u hu
local notation "W" => V (Copies n) u hu
local notation "D" => shared n u hu

abbrev Similar (X Y : W → W) : Prop :=
  ∃ j : W ≃ₗ[ℚ] W, (∀ x, j (X x) = Y (j x)) ∧
    ∀ {K : Type} [Fintype K] {P : Set (K → W)}, (D).has P →
      ∀ v, v ∈ P ↔ j ∘ v ∈ P

variable {E C : Type} {p q : E → Copies n} {c d : Copies n → C} {A : C → V (Copies n) u hu → V (Copies n) u hu}
  {X Y : V (Copies n) u hu → V (Copies n) u hu}
  (ha : ∀ b, (ambient (model (Copies n) u hu)).alg.has (ScalarTerms.graph (A b)))
  (hx : ∀ i x, broadcast u hu i (X x) = A (c i) (broadcast u hu i x))
  (hy : ∀ i x, broadcast u hu i (Y x) = A (d i) (broadcast u hu i x))

include ha hx hy
theorem refine_copies (a : Allocation u hu p) (b : Allocation u hu q)
    (eq : ∀ e, c (p e) = d (q e)) : Similar X Y := by
  choose g hg using fun x => b.onto_fixed (a.encode x) (a.fixed x)
  have bij : Bijective g := by
    refine ⟨fun x y h => a.inj (by rw [← hg,← hg,h]),fun y => ?_⟩
    obtain ⟨x,h⟩ := a.onto_fixed (b.encode y) (b.fixed y)
    exact ⟨x,b.inj ((hg x).trans h)⟩
  have fix : ∀ {K : Type} [Fintype K] {P : Set (K → W)}, (D).has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P := by
    intro K _ P hp v
    rw [a.reads hp v,b.reads hp (g ∘ v)]
    simp only [comp_apply,hg]
  let j : W ≃ₗ[ℚ] W :=
    { Equiv.ofBijective g bij with
      map_add' := fun x y => ((fix (raw n u hu).linear.sum
        (ScalarWitness.plug (ScalarLift.pair x y) (x+y))).mp rfl).symm
      map_smul' := fun k x => ((fix ((raw n u hu).linear.scalar k)
        (ScalarLift.pair x (k • x))).mp rfl).symm }
  have inter : ∀ x, g (X x) = Y (g x) := by
    intro x
    apply b.inj
    funext e
    rw [hg,a.intertwine ha hx,b.intertwine ha hy,eq,hg]
  exact ⟨j,inter,fix⟩

theorem by_support (h : Set.range c = Set.range d) : Similar X Y := by
  classical
  let R := {z : Copies n × Copies n // c z.1 = d z.2}
  let f : R → Copies n := fun z => z.val.1
  let g : R → Copies n := fun z => z.val.2
  have hf : Surjective f := by
    intro i
    have hi : c i ∈ Set.range d := h ▸ Set.mem_range_self i
    obtain ⟨j,hj⟩ := hi
    exact ⟨⟨(i,j),hj.symm⟩,rfl⟩
  have hg : Surjective g := by
    intro j
    have hj : d j ∈ Set.range c := h.symm ▸ Set.mem_range_self j
    obtain ⟨i,hi⟩ := hj
    exact ⟨⟨(i,j),hi⟩,rfl⟩
  exact refine_copies ha hx hy (Classical.choice (Allocation.exists_of_surjective hf))
    (Classical.choice (Allocation.exists_of_surjective hg)) (fun z => z.property)

#print axioms refine_copies
#print axioms by_support

end Graviterra.Gaussian.Cycle
end

end ScalarCopiesSupport

section ScalarMixMasks

/-!
# Graviterra — splitting an arithmetic label into two groups of copies

On a label invariant under all coordinate selections, each group has
its exact fraction of the rank. A single mask already suffices for
rank additivity.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s : Finset I)

theorem complement_sum (x : V I u hu) : mask u hu s x + mask u hu sᶜ x = x := by
  obtain ⟨f,rfl⟩ := onto _ x
  erw [mask_raw,mask_raw,← map_add]
  apply congrArg
  funext n w i
  change (if i ∈ s then f n w i else 0) + (if i ∈ sᶜ then f n w i else 0) = f n w i
  by_cases h : i ∈ s <;> simp [h]

theorem complement_zero (x : V I u hu) : mask u hu s (mask u hu sᶜ x) = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw u hu sᶜ f]
  refine (mask_raw u hu s (fun n w j => if j ∈ sᶜ then f n w j else 0)).trans ?_
  rw [← (realize (model I u hu)).map_zero]
  apply congrArg
  funext n w i
  change (if i ∈ s then (if i ∈ sᶜ then f n w i else 0) else 0) = 0
  by_cases h : i ∈ s <;> simp [h]

theorem mask_twice (x : V I u hu) : mask u hu s (mask u hu s x) = mask u hu s x :=
  inside u hu x (Finset.Subset.refl _)

variable {J : Type} [Fintype J] {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {P : Set (J → V I u hu)}

theorem masked_sum (hp : (ambient (model I u hu)).alg.has P)
    (stable : ∀ v ∈ P, mask u hu sᶜ ∘ v ∈ P) :
    rank P = rank (piece P s) + rank (piece P sᶜ) := by
  have e : part (act (mask u hu s) J) P = piece P sᶜ := by
    apply Subset.antisymm
    · intro v hv
      refine ⟨v,hv.1,?_⟩
      funext j
      have a : mask u hu s (v j) = 0 := congrFun hv.2 j
      simpa only [a,zero_add] using! complement_sum u hu s (v j)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨stable v hv,funext fun j => complement_zero u hu s (v j)⟩
  rw [← e]
  exact nullity (ranks _) (act_has (mask_graph _ _ _)) hp

def fraction (s : Finset I) : ℝ := (s.card : ℝ) / Fintype.card I

omit [DecidableEq I] in
theorem fraction_nonneg : 0 ≤ fraction s := by unfold fraction; positivity

omit [DecidableEq I] in
theorem fraction_le : fraction s ≤ 1 := by
  have h : (s.card : ℝ) ≤ Fintype.card I := Nat.cast_le.mpr (Finset.card_le_univ _)
  exact div_le_one_of_le₀ h (by positivity)

theorem fraction_compl : fraction sᶜ = 1 - fraction s := by
  unfold fraction
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ s),sub_div,div_self (by positivity)]

theorem masked_rank (hp : (ambient (model I u hu)).alg.has P)
    (stable : ∀ e : Selector I, ∀ v ∈ P, frame u hu e ∘ v ∈ P) :
    rank (piece P s) = fraction s * rank P := by
  let j : I := Classical.arbitrary I
  rw [pieces hp stable j,← diagonal_rank hp stable j,fraction,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

#print axioms complement_sum
#print axioms complement_zero
#print axioms masked_sum
#print axioms fraction_compl
#print axioms masked_rank

end Graviterra.Gaussian.Cycle
end

end ScalarMixMasks

section ScalarMixKernel

/-!
# Graviterra — a rank identity for experiments on groups of copies

Two operators agreeing on a group of copies and commuting with its
mask have solution sets with the same projection to that group.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → V I u hu)} {X Y Z A : V I u hu →+ V I u hu}
  (i o : K → J)

def StableCopies (P : Set (J → V I u hu)) :=
  ∀ e : Selector I, ∀ v ∈ P, frame u hu e ∘ v ∈ P

def Uniform (X : V I u hu →+ V I u hu) :=
  ∀ e : Selector I, ∀ v, X (frame u hu e v) = frame u hu e (X v)

omit [Fintype J] [Fintype K] [DecidableEq I] in
theorem move_kernel (h : ∀ v ∈ P, A ∘ v ∈ P) (eq : ∀ x, Y (A x) = A (X x))
    {v : J → V I u hu} (hv : v ∈ part (residual i o X) P) :
    A ∘ v ∈ part (residual i o Y) P := by
  refine ⟨h _ hv.1,(res_zero _ _ _ _).mpr ?_⟩
  exact fun k => (congrArg A ((res_zero _ _ _ _).mp hv.2 k)).trans (eq _).symm

omit [Fintype J] [Fintype K] [DecidableEq I] in
theorem uniform_kernel (h : StableCopies P) (eq : Uniform X) :
    StableCopies (part (residual i o X) P) :=
  fun e _ hv => move_kernel i o (h e) (eq e) hv

omit [Fintype J] [Fintype K] in
theorem kernel_mask (s : Finset I) (h : StableCopies P)
    (eq : ∀ x, Y (mask u hu s x) = mask u hu s (X x)) :
    piece (part (residual i o X) P) s ⊆ piece (part (residual i o Y) P) s := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,move_kernel i o (A := mask u hu s) (h _) eq hv,funext fun _ => mask_twice _ _ _ _⟩

structure SplitsAt (s : Finset I) (X Y : V I u hu →+ V I u hu) : Prop where
  fwd : ∀ x, Y (mask u hu s x) = mask u hu s (X x)
  rev : ∀ x, X (mask u hu s x) = mask u hu s (Y x)
  unif : Uniform Y

omit [Fintype J] [Fintype K] in
theorem coincide {s : Finset I} (h : StableCopies P) (e : SplitsAt s X Y) :
    piece (part (residual i o X) P) s = piece (part (residual i o Y) P) s :=
  Subset.antisymm (kernel_mask i o s h e.fwd) (kernel_mask i o s h e.rev)

omit [Fintype J] [Fintype K] in
theorem SplitsAt.stable {s : Finset I} (e : SplitsAt s X Y) (h : StableCopies P) :
    ∀ v ∈ part (residual i o X) P, mask u hu s ∘ v ∈ part (residual i o X) P := by
  intro v hv
  refine move_kernel i o (A := mask u hu s) (h _) ?_ hv
  intro x
  exact (e.rev _).trans (((e.unif _ _).symm).trans (e.fwd _))

variable (hp : (ambient (model I u hu)).alg.has P) (stable : StableCopies P)
  (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
  (hy : (ambient (model I u hu)).alg.has (ScalarTerms.graph Y))
  (hz : (ambient (model I u hu)).alg.has (ScalarTerms.graph Z))
  {s : Finset I} (left : SplitsAt s X Y) (right : SplitsAt sᶜ X Z)

include hp stable hx hy hz left right

theorem rank_mix :
    rank (part (residual i o X) P) =
      fraction s * rank (part (residual i o Y) P) +
      (1-fraction s) * rank (part (residual i o Z) P) := by
  rw [masked_sum s (part_has (graph_residual i o hx) hp) (right.stable i o stable),
    coincide i o stable left,coincide i o stable right,
    masked_rank s (part_has (graph_residual i o hy) hp) (uniform_kernel i o stable left.unif),
    masked_rank sᶜ (part_has (graph_residual i o hz) hp) (uniform_kernel i o stable right.unif),
    fraction_compl]

#print axioms move_kernel
#print axioms kernel_mask
#print axioms coincide
#print axioms rank_mix

end Graviterra.Gaussian.Cycle
end

end ScalarMixKernel

section ScalarMixAction

/-!
# Graviterra — an invertible mixture of identity and shear

A fraction of the copies use the identity and the rest use the
original shear. The operator preserves every common Gaussian cut.
All formulas concern the actual arithmetic realization.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (s : Finset I)

def maskStage : Operators (model I u hu) :=
  frameStage u hu (fun j => if j ∈ s then some j else none)

def hybrid := liftEnd (model I u hu)
  (maskStage u hu s + stageShear I u hu * maskStage u hu sᶜ)

theorem hybrid_apply (v : V I u hu) :
    hybrid u hu s v = mask u hu s v + shear I u hu (mask u hu sᶜ v) := by
  obtain ⟨f,rfl⟩ := onto _ v
  unfold hybrid shear mask frame
  rw [liftEnd_apply,liftEnd_apply,liftEnd_apply,liftEnd_apply,← map_add]
  rfl

theorem hybrid_graph :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (hybrid u hu s)) := by
  exact has_graph _ _

omit [DecidableEq I] in
theorem uniform_shear : Uniform (shear I u hu) :=
  fun e v => (frame_commute u hu e (fun n => Shear.U (depth n) (slots n)) v).symm

theorem reverse_zero (x : V I u hu) : mask u hu sᶜ (mask u hu s x) = 0 := by
  simpa only [compl_compl] using complement_zero u hu sᶜ x

theorem first_mask (v : V I u hu) : mask u hu s (hybrid u hu s v) = mask u hu s v := by
  rw [hybrid_apply,map_add,mask_twice,← show shear I u hu (mask u hu s (mask u hu sᶜ v)) =
    mask u hu s (shear I u hu (mask u hu sᶜ v)) from uniform_shear u hu _ _,
    complement_zero]
  exact (congrArg (fun z => mask u hu s v + z) (shear I u hu).map_zero).trans (add_zero _)

theorem second_mask (v : V I u hu) :
    mask u hu sᶜ (hybrid u hu s v) = shear I u hu (mask u hu sᶜ v) := by
  rw [hybrid_apply,map_add,reverse_zero,zero_add,← show shear I u hu (mask u hu sᶜ (mask u hu sᶜ v)) =
    mask u hu sᶜ (shear I u hu (mask u hu sᶜ v)) from uniform_shear u hu _ _,mask_twice]

theorem first_split : SplitsAt s (hybrid u hu s) (AddMonoidHom.id _) := by
  refine ⟨fun x => (first_mask u hu s x).symm,?_,fun _ _ => rfl⟩
  intro x
  refine (hybrid_apply u hu s (mask u hu s x)).trans ?_
  rw [mask_twice,reverse_zero]
  exact (congrArg (fun z => mask u hu s x + z) (shear I u hu).map_zero).trans (add_zero _)

theorem second_split : SplitsAt sᶜ (hybrid u hu s) (shear I u hu) := by
  refine ⟨fun x => (second_mask u hu s x).symm,?_,uniform_shear u hu⟩
  intro x
  refine (hybrid_apply u hu s (mask u hu sᶜ x)).trans ?_
  rw [complement_zero,zero_add,mask_twice]
  exact uniform_shear u hu _ _

theorem hybrid_bijective : Bijective (hybrid u hu s) := by
  constructor
  · intro x y h
    have e := congrArg (mask u hu s) h
    have f := congrArg (mask u hu sᶜ) h
    rw [first_mask,first_mask] at e
    rw [second_mask,second_mask] at f
    exact (complement_sum u hu s x).symm.trans
      ((congrArg₂ (· + ·) e ((shear_bijective I u hu).1 f)).trans (complement_sum u hu s y))
  intro y
  obtain ⟨z,rfl⟩ := (shear_bijective I u hu).2 y
  refine ⟨mask u hu s (shear I u hu z) + mask u hu sᶜ z,?_⟩
  rw [hybrid_apply,map_add,mask_twice,complement_zero,add_zero,map_add (mask u hu sᶜ),
      reverse_zero,zero_add,mask_twice,show shear I u hu (mask u hu sᶜ z) =
        mask u hu sᶜ (shear I u hu z) from uniform_shear u hu _ _,complement_sum]

variable (n : ℕ) (s : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]

theorem hybrid_keeps : Preserves (shared n u hu) (hybrid u hu s) := by
  intro J _ P hp v hv
  have h : mask u hu s ∘ v ∈ P := keep n u hu _ hp v hv
  have h' : mask u hu sᶜ ∘ v ∈ P := keep n u hu _ hp v hv
  have e := (reference n u hu).keep hp _ h'
  have ha := (raw n u hu).inside hp
  have b := (ambient _).diff ha h ((ambient _).diff ha ((ambient _).zero ha) e)
  rw [zero_sub,sub_neg_eq_add] at b
  have eq : hybrid u hu s ∘ v = mask u hu s ∘ v +
      shear (Copies n) u hu ∘ mask u hu sᶜ ∘ v := funext fun _ => hybrid_apply _ _ _ _
  rw [eq]
  exact b

#print axioms hybrid_graph
#print axioms first_split
#print axioms second_split
#print axioms hybrid_bijective
#print axioms hybrid_keeps

end Graviterra.Gaussian.Cycle
end

end ScalarMixAction

section ScalarMixThree

/-!
# Graviterra — rank splitting for three sets of copies

We use disjoint masks for the first two components. Their common
complement supplies the third component. Projected kernel ranks then
mix with weights exactly equal to the fractions of copies.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {s t : Finset I} {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → V I u hu)}

theorem mask_cap (s t : Finset I) (v : V I u hu) :
    mask u hu s (mask u hu t v) = mask u hu (s ∩ t) v := by
  obtain ⟨f,rfl⟩ := onto _ v
  simp only [mask_raw]
  refine (mask_raw u hu s (fun n w j => if j ∈ t then f n w j else 0)).trans ?_
  apply congrArg
  funext m w i
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b]

theorem mask_comm (s t : Finset I) (v : V I u hu) :
    mask u hu s (mask u hu t v) = mask u hu t (mask u hu s v) := by
  rw [mask_cap,mask_cap,Finset.inter_comm]

theorem mask_zero (dis : Disjoint s t) (v : V I u hu) :
    mask u hu s (mask u hu t v) = 0 := by
  rw [mask_cap,Finset.disjoint_iff_inter_eq_empty.mp dis,empty]

theorem mask_join (dis : Disjoint s t) (v : V I u hu) :
    mask u hu (s ∪ t) v = mask u hu s v + mask u hu t v := by
  obtain ⟨f,rfl⟩ := onto _ v
  erw [mask_raw,mask_raw,mask_raw,← map_add]
  apply congrArg
  funext m w i
  change (if i ∈ s ∪ t then f m w i else 0) =
    (if i ∈ s then f m w i else 0) + (if i ∈ t then f m w i else 0)
  by_cases a : i ∈ s
  · simp [a,Finset.disjoint_left.mp dis a]
  simp [a]

omit [Fintype J] in
theorem piece_cap (P : Set (J → V I u hu)) (s t : Finset I) :
    piece (piece P t) s = piece P (s ∩ t) := by
  unfold piece
  rw [image_image]
  exact congrArg (fun f => f '' P) (funext fun _ => funext fun _ => mask_cap _ _ _)

theorem mask_three (hp : (ambient (model I u hu)).alg.has P)
    (h : ∀ r : Finset I, ∀ v ∈ P, mask u hu r ∘ v ∈ P) (dis : Disjoint s t) :
    rank P = rank (piece P s) + rank (piece P t) + rank (piece P (s ∪ t)ᶜ) := by
  have e : t ∩ sᶜ = t := by
    ext i
    by_cases a : i ∈ t
    · simp [a,Finset.disjoint_left.mp dis.symm a]
    simp [a]
  have f : tᶜ ∩ sᶜ = (s ∪ t)ᶜ := by ext i; simp [and_comm]
  have k : ∀ v ∈ piece P sᶜ, mask u hu tᶜ ∘ v ∈ piece P sᶜ := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,h _ v hv,funext fun _ => mask_comm _ _ _⟩
  have q := image_has (act_has (mask_graph u hu sᶜ)) hp
  rw [masked_sum s hp (h _),masked_sum (P := piece P sᶜ) t q k,piece_cap,piece_cap,e,f,add_assoc]

variable {X A B C : V I u hu →+ V I u hu} (i o : K → J)
  (hp : (ambient (model I u hu)).alg.has P) (stable : StableCopies P)
  (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
  (ha : (ambient (model I u hu)).alg.has (ScalarTerms.graph A))
  (hb : (ambient (model I u hu)).alg.has (ScalarTerms.graph B))
  (hc : (ambient (model I u hu)).alg.has (ScalarTerms.graph C))
  (left : SplitsAt s X A) (middle : SplitsAt t X B)
  (right : SplitsAt (s ∪ t)ᶜ X C)

theorem remaining (dis : Disjoint s t) :
    fraction (s ∪ t)ᶜ = 1 - fraction s - fraction t := by
  rw [fraction_compl,fraction,fraction,fraction,Finset.card_union_of_disjoint dis,
    Nat.cast_add,add_div,sub_add_eq_sub_sub]

include hp stable hx ha hb hc left middle right
theorem rank_three (dis : Disjoint s t)
    (eq : ∀ (r : Finset I) v, X (mask u hu r v) = mask u hu r (X v)) :
    rank (part (residual i o X) P) =
      fraction s * rank (part (residual i o A) P) +
      fraction t * rank (part (residual i o B) P) +
      (1-fraction s-fraction t) * rank (part (residual i o C) P) := by
  have h (r : Finset I) : ∀ v ∈ part (residual i o X) P,
      mask u hu r ∘ v ∈ part (residual i o X) P :=
    fun _ hv => move_kernel i o (A := mask u hu r) (stable _) (eq r) hv
  rw [mask_three (part_has (graph_residual i o hx) hp) h dis,
    coincide i o stable left,coincide i o stable middle,coincide i o stable right,
    masked_rank s (part_has (graph_residual i o ha) hp) (uniform_kernel i o stable left.unif),
    masked_rank t (part_has (graph_residual i o hb) hp) (uniform_kernel i o stable middle.unif),
    masked_rank _ (part_has (graph_residual i o hc) hp) (uniform_kernel i o stable right.unif),
    remaining dis]

#print axioms mask_cap
#print axioms mask_zero
#print axioms mask_join
#print axioms piece_cap
#print axioms mask_three
#print axioms rank_three

end Graviterra.Gaussian.Cycle
end

end ScalarMixThree

section ScalarMixTripleAction

/-!
# Graviterra — the identity, multiplication by two and a shear

The concrete operator uses three disjoint sets of Gaussian copies.
We retain the actual component masks and the original action.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

def twice (V : Type) [AddCommGroup V] : V →+ V := AddMonoidHom.id V + AddMonoidHom.id V

theorem twice_apply {V : Type} [AddCommGroup V] (x : V) : twice V x = x+x := rfl

theorem twice_old {V : Type} [AddCommGroup V] [Module ℚ V] {D : Old V}
    (l : WithLinear D ℚ) : D.has (ScalarTerms.graph (twice V)) :=
  D.pull (fun b : Option Bool => b.elim true (fun _ => false)) l.sum

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (s t : Finset I)

def tripleAction := liftEnd (model I u hu)
  (maskStage u hu (s ∪ t) + stageShear I u hu * maskStage u hu (s ∪ t)ᶜ + maskStage u hu t)

theorem triple_apply (v : V I u hu) :
    tripleAction u hu s t v = hybrid u hu (s ∪ t) v + mask u hu t v := by
  obtain ⟨f,rfl⟩ := onto _ v
  unfold tripleAction hybrid mask frame
  rw [liftEnd_apply,liftEnd_apply,liftEnd_apply,← map_add]
  rfl

theorem triple_graph :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (tripleAction u hu s t)) :=
  has_graph _ _

theorem triple_commutes (r : Finset I) (v : V I u hu) :
    tripleAction u hu s t (mask u hu r v) = mask u hu r (tripleAction u hu s t v) := by
  rw [triple_apply,triple_apply,hybrid_apply,hybrid_apply,map_add,map_add,
    mask_comm (s ∪ t) r,mask_comm t r,mask_comm (s ∪ t)ᶜ r]
  exact congrArg (fun z => mask u hu r (mask u hu (s ∪ t) v) + z + mask u hu r (mask u hu t v))
    (uniform_shear u hu _ _)

theorem hybrid_on {a r : Finset I} (h : a ⊆ r) (v : V I u hu) :
    hybrid u hu r (mask u hu a v) = mask u hu a v := by
  have b : mask u hu r (mask u hu a v) = mask u hu a v := by
    rw [mask_cap,Finset.inter_eq_right.mpr h]
  have c : mask u hu rᶜ (mask u hu a v) = 0 := by
    have d := complement_sum u hu r (mask u hu a v)
    rw [b] at d
    exact add_left_cancel (d.trans (add_zero _).symm)
  erw [hybrid_apply,b,c,AddMonoidHom.map_zero,add_zero]

theorem triple_first (dis : Disjoint s t) :
    SplitsAt s (tripleAction u hu s t) (AddMonoidHom.id _) := by
  have e (v) : tripleAction u hu s t (mask u hu s v) = mask u hu s v := by
    rw [triple_apply,hybrid_on u hu Finset.subset_union_left,mask_zero dis.symm,add_zero]
  exact ⟨fun v => (e v).symm.trans (triple_commutes _ _ _ _ _ _), e, fun _ _ => rfl⟩

theorem triple_second : SplitsAt t (tripleAction u hu s t) (twice _) := by
  have e (v) : tripleAction u hu s t (mask u hu t v) = twice _ (mask u hu t v) := by
    rw [triple_apply,hybrid_on u hu Finset.subset_union_right,mask_twice,twice_apply]
  refine ⟨fun v => (e v).symm.trans (triple_commutes _ _ _ _ _ _),?_,?_⟩
  · intro v; erw [e,twice_apply,twice_apply,map_add]
  intro a v
  rw [twice_apply,twice_apply,map_add]

theorem triple_rest : SplitsAt (s ∪ t)ᶜ (tripleAction u hu s t) (shear I u hu) := by
  have dis : Disjoint t (s ∪ t)ᶜ := Finset.disjoint_left.mpr fun _ h g =>
    (Finset.mem_compl.mp g) (Finset.mem_union_right _ h)
  have e (v) : tripleAction u hu s t (mask u hu (s ∪ t)ᶜ v) =
      mask u hu (s ∪ t)ᶜ (shear I u hu v) := by
    refine (triple_apply u hu s t (mask u hu (s ∪ t)ᶜ v)).trans ?_
    rw [mask_zero dis,add_zero]
    exact (second_split u hu (s ∪ t)).rev v
  refine ⟨?_,e,uniform_shear u hu⟩
  intro v
  exact (uniform_shear u hu _ v).trans
    ((e v).symm.trans (triple_commutes u hu s t (s ∪ t)ᶜ v))

theorem triple_keeps {D : Old (V I u hu)}
    (hd : InAmbient (ambient (model I u hu)) D)
    (h : Preserves D (hybrid u hu (s ∪ t))) (a : Preserves D (mask u hu t)) :
    Preserves D (tripleAction u hu s t) := by
  intro J _ P hp v hv
  have q := hd hp
  have b := (ambient _).diff q (h hp _ hv) ((ambient _).diff q ((ambient _).zero q) (a hp _ hv))
  rw [zero_sub,sub_neg_eq_add] at b
  have e : tripleAction u hu s t ∘ v = hybrid u hu (s ∪ t) ∘ v + mask u hu t ∘ v :=
    funext fun _ => triple_apply _ _ _ _ _
  rwa [e]

#print axioms twice_old
#print axioms triple_graph
#print axioms triple_commutes
#print axioms triple_first
#print axioms triple_second
#print axioms triple_rest
#print axioms triple_keeps

end Graviterra.Gaussian.Cycle
end

end ScalarMixTripleAction

section ScalarEquality

/-!
# Graviterra — exact attainment of the input rank bound

At the identity parameter the test Xv = v recovers the whole old
domain, at every other parameter and at the shear it recovers zero.
This attains the variation and absolute mean bounds with arbitrary
input rank, even for the smallest observations.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U) [Fintype I] {P : Set (I → V)}

omit [Fintype I] in
theorem id_response (X : V →+ V) (h : ∀ x, X x = x) :
    response P id id id X = P := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu.1
  exact fun hv => ⟨v,⟨hv,(res_zero _ _ _ _).mpr fun j => (h _).symm⟩,rfl⟩

omit [Fintype I] in
theorem zero_response (X : V →+ V) (hp : 0 ∈ P) (h : ∀ x, x = X x → x = 0) :
    response P id id id X = {0} := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact funext fun j => h _ ((res_zero _ _ _ _).mp hu.2 j)
  intro h
  rw [mem_singleton_iff] at h
  subst v
  exact ⟨0,⟨hp,(residual id id X).map_zero⟩,rfl⟩

variable (hp : D.has P) {e : E} (he : ∀ x, C e x = x)
include M hp he

theorem Setup.id_score [DecidableEq E] (c : E) :
    score S P id id id (C c) = if c = e then S.G.d P else 0 := by
  unfold score
  split
  · subst c
    rw [id_response _ he]
  rename_i h
  rw [zero_response _ (H.zero (M.old hp)) (fun x hx =>
    M.ordinary.sep _ _ (Ne.symm h) _ ((he x).trans hx)),M.ranks.empty]

theorem Setup.shear_score : score S P id id id (U 0) = 0 := by
  unfold score
  rw [zero_response _ (H.zero (M.old hp)) (fun x hx =>
    M.separate e 0 _ ((he x).trans hx)),M.ranks.empty]

theorem Setup.attains (s : Finset E) (hs : e ∈ s) :
    (∑ c ∈ s, |score S P id id id (C c) - score S P id id id (U 0)|) =
      S.G.d (select id '' P) ∧
    |(∑ c ∈ s, score S P id id id (C c)) / s.card - score S P id id id (U 0)| =
      S.G.d (select id '' P) / s.card := by
  classical
  have hi : select id '' P = P := image_id _
  have h₀ := nonneg M.ranks (M.old hp)
  have heq (c : E) : |score S P id id id (C c) - score S P id id id (U 0)| =
      score S P id id id (C c) := by
    rw [M.shear_score hp he,sub_zero,M.id_score hp he]
    split
    · exact abs_of_nonneg h₀
    exact abs_zero
  simp only [heq]
  simp only [M.shear_score hp he,sub_zero,M.id_score hp he,Finset.sum_ite_eq',
    ite_eq_left hs,hi,abs_of_nonneg (div_nonneg h₀ (Nat.cast_nonneg _)),and_self]

#print axioms Setup.id_score
#print axioms Setup.shear_score
#print axioms Setup.attains

end Graviterra.ScalarTable
end

end ScalarEquality

section ScalarMixScores

/-!
# Graviterra — every hybrid score is the corresponding average

The same mixing weight works before and after an arbitrary output
projection. The input and output arities may differ.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → V (Copies n) u hu)} (i o : J → I) (k : K → I)

local notation "W" => V (Copies n) u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => hybrid u hu s
local notation "𝟙" => AddMonoidHom.id W

theorem old_id : (shared n u hu).has (ScalarTerms.graph 𝟙) := (shared n u hu).diag

theorem hybrid_kernel (hp : (shared n u hu).has P) :
    rank (part (residual i o X₀) P) = fraction s * rank (part (residual i o 𝟙) P) +
      (1-fraction s) * rank (part (residual i o U₀) P) :=
  rank_mix i o ((raw n u hu).inside hp) (fun e => keep n u hu e hp)
    (hybrid_graph u hu s) ((raw n u hu).inside (old_id n u hu))
    (reference n u hu).graph (first_split u hu s) (second_split u hu s)

theorem hybrid_score (hp : (shared n u hu).has P) :
    score T P i o k X₀ = fraction s * score T P i o k 𝟙 +
      (1-fraction s) * score T P i o k U₀ := by
  have hq : (shared n u hu).has (part (select k) P) :=
    (shared n u hu).cap hp (ScalarMatrixRules.map_preimage (select_has _ k) (bot_has _))
  have a := hybrid_kernel n u hu s i o hp
  have b := hybrid_kernel n u hu s i o hq
  have h := (raw n u hu).inside hp
  rw [projected i o k h (hybrid_graph u hu s),projected i o k h ((raw n u hu).inside (old_id n u hu)),
      projected i o k h (reference n u hu).graph,b] at a
  linarith only [a]

theorem ref_score (hp : (shared n u hu).has P) : score T P id id id U₀ = 0 := by
  have hi (x) : action (Copies n) u hu 1 x = x := by rw [map_one]; rfl
  simpa only [Cubic.orbit,pow_zero,pow_one] using
    (experiment (Copies n) u hu).shear_score (inside_observed n u hu hp) hi

theorem fixed_score (hp : (shared n u hu).has P) :
    score T P id id id X₀ = fraction s * rank P := by
  rw [hybrid_score n u hu s id id id hp,ref_score n u hu hp,mul_zero,add_zero,
    score,id_response _ (fun _ => rfl)]
  rfl

theorem fixed_unit :
    score T (univ : Set (Unit → W)) id id id X₀ = fraction s := by
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [fixed_score n u hu s (shared n u hu).full,h,Fintype.card_unit,Nat.cast_one,mul_one]

#print axioms hybrid_kernel
#print axioms hybrid_score
#print axioms fixed_score
#print axioms fixed_unit

end Graviterra.Gaussian.Cycle
end

end ScalarMixScores

section ScalarMixTripleScores

/-!
# Graviterra — the two-atom formula on the concrete Gaussian diagram

The weights of the two visible components are the fractions assigned
to identity and multiplication by two. The remaining copies use the
original shear. Only the tests shared across copies are given.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s t : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → V (Copies n) u hu)} (i o : J → I) (k : K → I)

local notation "W" => V (Copies n) u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t
local notation "𝟙" => AddMonoidHom.id W

local notation "D" => shared n u hu
local notation "𝟚" => twice W
variable (dis : Disjoint s t)

theorem twice_keep : Preserves D 𝟚 := by
  intro J _ P hp v hv
  have a := (raw n u hu).inside hp
  have b := (ambient _).diff a hv ((ambient _).diff a ((ambient _).zero a) hv)
  rw [zero_sub,sub_neg_eq_add] at b
  exact b

theorem triple_keep : Preserves D X₀ :=
  triple_keeps u hu s t (raw n u hu).inside (hybrid_keeps u hu n _) (keep n u hu _)

include dis
theorem triple_kernel (hp : (D).has P) :
    rank (part (residual i o X₀) P) = fraction s * rank (part (residual i o 𝟙) P) +
      fraction t * rank (part (residual i o 𝟚) P) +
      (1-fraction s-fraction t) * rank (part (residual i o U₀) P) :=
  rank_three i o ((raw n u hu).inside hp) (fun e => keep n u hu e hp)
    (triple_graph u hu s t) ((raw n u hu).inside (old_id n u hu))
    ((raw n u hu).inside (twice_old (raw n u hu).linear))
    (reference n u hu).graph (triple_first u hu s t dis) (triple_second u hu s t)
    (triple_rest u hu s t) dis (triple_commutes u hu s t)

theorem triple_score (hp : (D).has P) :
    score T P i o k X₀ = fraction s * score T P i o k 𝟙 +
      fraction t * score T P i o k 𝟚 +
      (1-fraction s-fraction t) * score T P i o k U₀ := by
  have hq : (D).has (part (select k) P) :=
    (D).cap hp (ScalarMatrixRules.map_preimage (select_has _ k) (bot_has _))
  have a := triple_kernel n u hu s t i o dis hp
  have b := triple_kernel n u hu s t i o dis hq
  have h := (raw n u hu).inside hp
  rw [projected i o k h (triple_graph u hu s t),projected i o k h ((raw n u hu).inside (old_id n u hu)),
      projected i o k h ((raw n u hu).inside (twice_old (raw n u hu).linear)),
      projected i o k h (reference n u hu).graph,b] at a
  linarith only [a]

theorem concrete : Mixture D 𝟙 𝟚 U₀ X₀ (fraction s) (fraction t) := by
  have sep (x : W) (h : AddMonoidHom.id W x = twice W x) : x = 0 := by
    have e : x+0 = x+x := (add_zero _).trans h
    exact (add_left_cancel e).symm
  refine ⟨old_id n u hu,twice_old (raw n u hu).linear,sep,
    fun _ _ hv => hv,twice_keep n u hu,reference n u hu,triple_graph u hu s t,
    fraction_nonneg _,fraction_nonneg _,?_,?_⟩
  · rw [← remaining dis]; exact fraction_nonneg _
  exact fun hp => triple_kernel n u hu s t prev next dis hp

theorem formula (m : ℕ) :
    potential D X₀ m =
      max (((m:ℝ)+1)*fraction s-1) 0 + max (((m:ℝ)+1)*fraction t-1) 0 :=
  (concrete n u hu s t dis).formula (raw n u hu).inside (raw n u hu).closed (raw n u hu).linear m

theorem unit_probe :
    score T (univ : Set (Unit → W)) id id id X₀ = fraction s := by
  have f (x : W) (h : x = twice W x) : x = 0 :=
    (concrete n u hu s t dis).apart x h
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [triple_score n u hu s t id id id dis (D).full,ref_score n u hu (D).full]
  have e : score T (univ : Set (Unit → W)) id id id 𝟚 = 0 := by
    rw [score,zero_response _ (mem_univ _) f]
    exact (ranks _).empty
  rw [e,score,id_response _ (fun _ => rfl)]
  change fraction s * rank (univ : Set (Unit → W)) + _ + _ = _
  simp only [h,Fintype.card_unit,Nat.cast_one,mul_one,mul_zero,add_zero]

#print axioms triple_keep
#print axioms triple_kernel
#print axioms triple_score
#print axioms concrete
#print axioms formula
#print axioms unit_probe

end Graviterra.Gaussian.Cycle
end

end ScalarMixTripleScores

section ScalarCopiesThree

/-!
# Graviterra — conjugacy in the three-component family

The label none denotes the shear, and the other two labels denote
the two integer actions. Component multiplicities may change.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

theorem SplitsAt.component {s : Finset I} {X Y : V I u hu →+ V I u hu} (h : SplitsAt s X Y)
    {i : I} (hi : i ∈ s) (x : V I u hu) :
    broadcast u hu i (X x) = Y (broadcast u hu i x) := by
  rw [← at_mask u hu (X x) hi,← h.fwd,← show Y (broadcast u hu i (mask u hu s x)) =
    broadcast u hu i (Y (mask u hu s x)) from h.unif _ _,at_mask u hu x hi]

def colour (s t : Finset I) (i : I) : Option Bool :=
  if i ∈ t then some true else if i ∈ s then some false else none

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t r w : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "B" => broadcast u hu

def letter : Option Bool → W → W
  | none => shear (Copies n) u hu
  | some true => twice _
  | some false => id

theorem letter_graph (b) :
    (ambient (model (Copies n) u hu)).alg.has (ScalarTerms.graph (letter n u hu b)) := by
  cases b with
  | none => exact (reference n u hu).graph
  | some k =>
    cases k
    · exact (ambient _).alg.diag
    exact (raw n u hu).inside (twice_old (raw n u hu).linear)

omit [Module ℚ (V (Copies n) u hu)] in
theorem triple_component (dis : Disjoint s t) (i : Copies n) (x : W) :
    B i (tripleAction u hu s t x) = letter n u hu (colour s t i) (B i x) := by
  unfold colour
  split
  · rename_i h
    exact (triple_second u hu s t).component h x
  rename_i ht
  split
  · rename_i h
    exact (triple_first u hu s t dis).component h x
  rename_i hs
  exact (triple_rest u hu s t).component (i := i) (by simp [hs,ht]) x

theorem triple_similar (dis : Disjoint s t) (dis' : Disjoint r w)
    (h : Set.range (colour s t) = Set.range (colour r w)) :
    Similar (tripleAction u hu s t) (tripleAction u hu r w) :=
  by_support (letter_graph n u hu) (triple_component n u hu dis) (triple_component n u hu dis') h

#print axioms SplitsAt.component
#print axioms letter_graph
#print axioms triple_component
#print axioms triple_similar

end Graviterra.Gaussian.Cycle
end

end ScalarCopiesThree

section ScalarColumnDiscount

/-!
# Graviterra — an observable supremum without a complement assumption

Use the input as the readout. Charge its original rank minus the rank
of inputs already successful at the avoiding reference. The optimal
constant is precisely the quotient prediction rate. Other readouts
still have the bound with undiscounted input rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)}
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)} {a : ℝ}

def Discount (D : Old (Space S)) (X U : Space S →+ Space S) (a : ℝ) :=
  0 ≤ a ∧ ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)},
    D.has P → ∀ i o : J → I, score (ranked S) P i o i X - score (ranked S) P i o i U ≤
      a * (rank (select i '' P) - score (ranked S) P i o i U)

variable (hd : InAmbient (ambient S) D)
include hd

theorem QuotientTest.deterministic (h : QuotientTest D R Z) (v : J ⊕ J → Space S)
    (hv : v ∈ R) (hZ : select Sum.inl v ∈ Z) : select Sum.inr v ∈ Z := by
  let y : J ⊕ J → Space S := Sum.elim (select Sum.inl v) 0
  have hy : y ∈ R := h.saturated ⟨hZ,(ambient S).zero (hd h.zero)⟩
  have hz : (v-y) ∘ Sum.inl = 0 := sub_self (select Sum.inl v)
  have e : select Sum.inr v - 0 ∈ Z := h.vertical _ ((ambient S).diff (hd h.relation) hv hy) hz
  rwa [sub_zero] at e

variable (hu : Admissible D U)
include hu

theorem QuotientTest.reference (h : QuotientTest D R Z) :
    agreement R U = Z := by
  refine Subset.antisymm ?_ (h.inside hu.keep)
  rintro _ ⟨v,hv,rfl⟩
  exact hu.avoids h.relation h.zero Sum.inl Sum.inr (h.deterministic hd) v hv.1
    (funext ((res_zero _ _ _ _).mp hv.2))

theorem Discount.controls (h : Discount D X U a) : Controls D X a := by
  refine ⟨h.1,?_⟩
  intro J _ R Z p
  have e := h.2 p.relation Sum.inl Sum.inr
  change rank (agreement R X) - rank (agreement R U) ≤
    a * (rank (start R) - rank (agreement R U)) at e
  rwa [p.reference hd hu] at e

variable (i o : J → I)
omit hd hu [Fintype I] [Fintype J] in
theorem input_part :
    part (residual i o X) (part (select i) P) = part (residual i o U) (part (select i) P) := by
  ext v
  apply and_congr_right
  intro h
  rw [res_zero,res_zero]
  exact forall_congr' fun j => by
    have a : v (i j) = 0 := congrFun h.2 j
    rw [a,X.map_zero,U.map_zero]

theorem discount_cost (hp : D.has P) (hz : D.has Z)
    (det : VerticalIn (saturation i o P Z) Z) :
    rank (start (saturation i o P Z)) - rank Z ≤
      rank (select i '' P) - score (ranked S) P i o i U := by
  have h : response P i o i U ⊆ select i '' P ∩ Z := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1,rfl⟩,hu.avoids hp hz i o (of_vertical i o (hd hz) det) w hw.1
      (funext ((res_zero _ _ _ _).mp hw.2))⟩
  have f := select_has (ambient S).alg i
  have b := image_has f (hd hp)
  have m : rank (plus (select i '' P) Z) + rank (select i '' P ∩ Z) =
      rank (select i '' P) + rank Z := modular (ranks S) b (hd hz)
  have lo : score (ranked S) P i o i U ≤ rank (select i '' P ∩ Z) :=
    mono (ranks S) (image_has f (part_has (graph_residual i o hu.graph) (hd hp)))
      ((ambient S).alg.cap b (hd hz)) h
  rw [saturated_start i o (hd hz)]
  linarith only [m,lo]

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include cl l hx keep

theorem Controls.discount (h : Controls D X a) : Discount D X U a := by
  refine ⟨h.1,?_⟩
  intro I J _ _ P hp i o
  obtain ⟨Z,hz,hr,det,f⟩ := quotient_formula i o hd l cl hu hp
  have e := (f X hx keep).2
  rw [projected i o i (hd hp) hx,projected i o i (hd hp) hu.graph,
    input_part (X := X) (U := U) i o,add_sub_add_right_eq_sub] at e
  rw [e]
  exact (h.2 ⟨hr,hz,det,includes_rect i o (hd hp)⟩).trans
    (mul_le_mul_of_nonneg_left (discount_cost hd hu i o hp hz det) h.1)

theorem discount_iff : Discount D X U a ↔ rate D X ≤ a :=
  ⟨fun h => rate_le (h.controls hd hu),fun h =>
    Controls.discount hd hu cl l hx keep ((controls_iff hd hx).mpr h)⟩

#print axioms QuotientTest.reference
#print axioms Discount.controls
#print axioms discount_cost
#print axioms Controls.discount
#print axioms discount_iff

end Graviterra.ScalarIteration
end

end ScalarColumnDiscount
