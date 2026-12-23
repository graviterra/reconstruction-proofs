module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.Order.MonotoneConvergence
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part10
public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part12

@[expose] public section

section ColumnMinimumLimits

/-!
# Graviterra — chain continuity on an old arity

On a chain, symmetric rank distance equals the absolute difference of
ranks. Completeness of the arithmetic rank metric and rank closure of
the arity therefore give an old limit. The estimate for intersection
with a fixed target identifies this limit with the lattice extremum.
This proof never identifies a countable join with an algebraic union.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set Filter Topology Primary.Minimum
attribute [local instance] Hat.rankMetric Hat.rank_complete
variable {S : Hat.System} {I : Type} [Fintype I] {P Q B : Set (I → Space S)}

theorem loss (hp : Named P) (hq : Named Q) (hb : Named B) :
    rank (P ∩ B) - rank (Q ∩ B) ≤ gap P Q := by
  have a := modular (cap hp hb) (cap hp hq)
  have b := mono (sum (cap hp hb) (cap hp hq)) hp (by
    rintro _ ⟨_,hu,_,hv,rfl⟩
    exact add hp hu.1 hv.1)
  have c := mono (cap (cap hp hb) (cap hp hq)) (cap hq hb)
    (fun _ e => ⟨e.2.2,e.1.2⟩)
  unfold gap
  linarith only [a,b,c,mono (cap hp hq) hq inter_subset_right]

theorem rank_dist (hp : Named P) (hq : Named Q) (hb : Named B) :
    dist (rank (P ∩ B)) (rank (Q ∩ B)) ≤ gap P Q := by
  rw [Real.dist_eq]
  have h := loss hq hp hb
  rw [gap,inter_comm Q P,add_comm (rank Q)] at h
  exact abs_sub_le_iff.mpr ⟨loss hp hq hb,h⟩

namespace Cell
variable {A : Arity S I}

def embed (x : Cell A) : Hat.Object S I := ⟨x.val,x.named⟩

lemma dist_le {x y : Cell A} (h : x ≤ y) :
    dist x.embed y.embed = dist x.size y.size := by
  change gap x.val y.val = _
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (strict_size.monotone h)),
    gap,inter_eq_self_of_subset_left h]
  unfold size
  ring

def contact (B : Set (I → Space S)) (x : Cell A) := rank (x.val ∩ B)

theorem contact_limit {u : ℕ → Cell A} {z : Cell A} (hb : Named B)
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed)) :
    Tendsto (fun n => contact B (u n)) atTop (𝓝 (contact B z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp h)
  exact fun n => rank_dist (u n).named z.named hb

theorem size_limit {u : ℕ → Cell A} {z : Cell A}
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed)) :
    Tendsto (fun n => (u n).size) atTop (𝓝 z.size) := by
  simpa only [contact,inter_univ,size] using contact_limit (A.named A.full) h

lemma below_of_contact {x y : Cell A} (h : rank (x.val ∩ y.val) = x.size) : x ≤ y := by
  have e : x.val ∩ y.val = x.val := by
    by_contra ne
    exact (strict (cap x.named y.named) x.named inter_subset_left ne).ne h
  exact fun _ hx => (e.symm.subset hx).2

theorem lower {u : ℕ → Cell A} {z y : Cell A}
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed))
    (e : ∀ᶠ n in atTop, y ≤ u n) : y ≤ z := by
  apply below_of_contact
  rw [inter_comm]
  exact tendsto_nhds_unique_of_eventuallyEq (contact_limit y.named h)
    tendsto_const_nhds (e.mono (fun _ h' => congrArg rank (inter_eq_self_of_subset_right h')))

theorem upper {u : ℕ → Cell A} {z y : Cell A}
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed))
    (e : ∀ᶠ n in atTop, u n ≤ y) : z ≤ y := by
  apply below_of_contact
  exact tendsto_nhds_unique_of_eventuallyEq (contact_limit y.named h) (size_limit h)
    (e.mono (fun _ h' => congrArg rank (inter_eq_self_of_subset_left h')))

theorem converges (u : ℕ → Cell A) (chain : ∀ i j, u i ≤ u j ∨ u j ≤ u i)
    (h : CauchySeq (fun n => (u n).size)) :
    ∃ z : Cell A, Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed) := by
  have c : CauchySeq (fun n => (u n).embed) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp h ε he
    refine ⟨k,fun i hi j hj => ?_⟩
    rcases chain i j with a|a
    · exact (dist_le a).trans_lt (hk i hi j hj)
    exact (dist_comm _ _).trans_lt ((dist_le a).trans_lt (hk j hj i hi))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete c
  have old : A.has v.val := by
    apply A.closed v.property
    intro ε he
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hv ε he).exists
    exact ⟨_,(u i).old,(dist_comm v (u i).embed).trans_lt hi⟩
  exact ⟨⟨_,old⟩,hv⟩

theorem up_limit (u : ℕ → Cell A) (hu : Monotone u) :
    Tendsto (fun n => (u n).embed) atTop (𝓝 (⨆ n, u n).embed) := by
  have h : Monotone (fun n => (u n).size) := strict_size.monotone.comp hu
  have b : BddAbove (range (fun n => (u n).size)) :=
    ⟨size (⊤ : Cell A),by rintro _ ⟨i,rfl⟩; exact strict_size.monotone le_top⟩
  obtain ⟨z,hz⟩ := converges u (fun i j => (le_total i j).imp (fun h => hu h) (fun h => hu h))
    (tendsto_atTop_ciSup h b).cauchySeq
  have eq : (⨆ n, u n) = z := le_antisymm
    (iSup_le fun i => lower hz ((eventually_ge_atTop i).mono fun _ hi => hu hi))
    (upper hz (Eventually.of_forall fun i => le_iSup u i))
  rwa [eq]

theorem down_limit (u : ℕ → Cell A) (hu : Antitone u) :
    Tendsto (fun n => (u n).embed) atTop (𝓝 (⨅ n, u n).embed) := by
  have h : Antitone (fun n => (u n).size) := fun _ _ le => strict_size.monotone (hu le)
  have b : BddBelow (range (fun n => (u n).size)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact nonneg (u i).named⟩
  obtain ⟨z,hz⟩ := converges u (fun i j => (le_total j i).imp (fun h => hu h) (fun h => hu h))
    (tendsto_atTop_ciInf h b).cauchySeq
  have eq : (⨅ n, u n) = z := le_antisymm
    (lower hz (Eventually.of_forall fun i => iInf_le u i))
    (le_iInf fun i => upper hz ((eventually_ge_atTop i).mono fun _ hi => hu hi))
  rwa [eq]

theorem continuous_size : ContinuousOrder (size (A := A)) :=
  ⟨fun _ hu => size_limit (up_limit _ hu),fun _ hu => size_limit (down_limit _ hu)⟩

theorem continuous_contact (hb : Named B) : ContinuousOrder (contact (A := A) B) :=
  ⟨fun _ hu => contact_limit hb (up_limit _ hu),fun _ hu => contact_limit hb (down_limit _ hu)⟩

end Cell
end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.rank_dist
#print axioms Graviterra.ColumnMinimum.Cell.up_limit
#print axioms Graviterra.ColumnMinimum.Cell.down_limit
#print axioms Graviterra.ColumnMinimum.Cell.continuous_size
#print axioms Graviterra.ColumnMinimum.Cell.continuous_contact

end
end ColumnMinimumLimits

section ColumnMinimumWeighted

/-!
# Graviterra — the weighted intersection objective

The coefficient of the old rank is unrestricted. A finite family of
arithmetic targets with nonnegative weights gives a bounded-below,
chain-continuous submodular objective. It admits a greatest minimizer
in the actual old arity.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set Primary.Minimum Filter Topology
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {A : Arity S I} {P Q B : Set (I → Space S)}

def value (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S)) (P : Set (I → Space S)) :=
  u * rank P - ∑ j, b j * rank (P ∩ W j)

omit [Fintype J] in
lemma super (hp : Named P) (hq : Named Q) (hb : Named B) :
    rank (P ∩ B) + rank (Q ∩ B) ≤ rank (join P Q ∩ B) + rank (P ∩ Q ∩ B) := by
  rw [← modular (cap hp hb) (cap hq hb)]
  have e : P ∩ B ∩ (Q ∩ B) = P ∩ Q ∩ B := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
  rw [e]
  refine add_le_add ?_ le_rfl
  apply mono (sum (cap hp hb) (cap hq hb)) (cap (sum hp hq) hb)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨⟨x,hx.1,y,hy.1,rfl⟩,add hb hx.2 hy.2⟩

variable (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S))
  (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, Named (W j))

omit [Fintype I] in
include hb in
lemma compare {R Z : Set (I → Space S)}
    (mass : rank P + rank Q = rank R + rank Z)
    (h : ∀ j, rank (R ∩ W j) + rank (Z ∩ W j) ≤ rank (P ∩ W j) + rank (Q ∩ W j)) :
    value u b W P + value u b W Q ≤ value u b W R + value u b W Z := by
  have e : ∑ j, b j * rank (R ∩ W j) + ∑ j, b j * rank (Z ∩ W j) ≤
      ∑ j, b j * rank (P ∩ W j) + ∑ j, b j * rank (Q ∩ W j) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (h j) (hb j)
  unfold value
  linarith only [e,congrArg (u * ·) mass]

include hb hw in
lemma combine (hp : Named P) (hq : Named Q) :
    value u b W (join P Q) + value u b W (P ∩ Q) ≤ value u b W P + value u b W Q :=
  compare u b W hb (modular hp hq) (fun j => super hp hq (hw j))

include hw in
theorem continuous : ContinuousOrder (fun x : Cell A => value u b W x.val) := by
  constructor
  · intro s hs
    exact ((Cell.continuous_size.up s hs).const_mul u).sub
      (tendsto_finsetSum _ fun j _ => ((Cell.continuous_contact (hw j)).up s hs).const_mul (b j))
  intro s hs
  exact ((Cell.continuous_size.down s hs).const_mul u).sub
    (tendsto_finsetSum _ fun j _ => ((Cell.continuous_contact (hw j)).down s hs).const_mul (b j))

include hb hw in
theorem bounded : BddBelow (range (fun x : Cell A => value u b W x.val)) := by
  let M := rank (univ : Set (I → Space S))
  refine ⟨min u 0 * M - ∑ j, b j * rank (W j),?_⟩
  rintro _ ⟨x,rfl⟩
  apply sub_le_sub
  · have le : rank x.val ≤ M := mono x.named (A.named A.full) (subset_univ _)
    exact (mul_le_mul_of_nonpos_left le (min_le_right u 0)).trans
      (mul_le_mul_of_nonneg_right (min_le_left u 0) (nonneg x.named))
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mono (cap x.named (hw j)) (hw j) inter_subset_right) (hb j)

include hb hw in
theorem largest (A : Arity S I) :
    ∃ P, A.has P ∧ (∀ Q, A.has Q → value u b W P ≤ value u b W Q) ∧
      ∀ Q, A.has Q → value u b W Q ≤ value u b W P → Q ⊆ P := by
  have sub (x y : Cell A) :
      value u b W (x ⊔ y).val + value u b W (x ⊓ y).val ≤
        value u b W x.val + value u b W y.val := by
    rw [Cell.sup_val,Cell.inf_val]
    exact combine u b W hb hw x.named y.named
  obtain ⟨z,minimal,maximum⟩ := greatest _ Cell.size Cell.strict_size
    (bounded u b W hb hw) (continuous u b W hw) sub
  exact ⟨_,z.old,fun Q h => minimal ⟨Q,h⟩,fun Q h e => maximum ⟨Q,h⟩ e⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.combine
#print axioms Graviterra.ColumnMinimum.continuous
#print axioms Graviterra.ColumnMinimum.largest

end
end ColumnMinimumWeighted

section ColumnMinimumTransport

/-!
# Graviterra — greatest minimizers are invariant under nonunits too

Apply rank-nullity to the map on P and on P intersected with the
preimage of P. Their kernels coincide. The exact rank identity so
obtained also applies after intersection with any invariant target.
It forces both new old labels to minimize whenever P does. The greatest
minimizer is therefore stable under the map. No inverse, splitting or
unit decomposition is used.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {A : Arity S I} {P B : Set (I → Space S)} {t : (I → Space S) → (I → Space S)}

def grow (t : (I → Space S) → (I → Space S)) (P : Set (I → Space S)) := join P (t '' P)
def stay (t : (I → Space S) → (I → Space S)) (P : Set (I → Space S)) := P ∩ t ⁻¹' P

structure Transport (A : Arity S I) (t : (I → Space S) → (I → Space S)) : Prop where
  push : ∀ {P}, A.has P → A.has (t '' P)
  pull : ∀ {P}, A.has P → A.has (t ⁻¹' P)
  image : ∀ {P}, Named P → Named (t '' P)
  preimage : ∀ {P}, Named P → Named (t ⁻¹' P)
  nullity : ∀ {P}, Named P → rank P = rank (t '' P) + rank {v ∈ P | t v = 0}

namespace Transport
variable (H : Transport A t)
include H

omit [Fintype J] in
lemma balance (hp : Named P) :
    rank (grow t P) + rank (stay t P) = rank P + rank P := by
  have h := H.nullity (cap hp (H.preimage hp))
  have e : t '' (P ∩ t ⁻¹' P) = P ∩ t '' P := by
    ext y
    exact ⟨fun ⟨x,hx,eq⟩ => ⟨eq ▸ (show t x ∈ P from hx.2),x,hx.1,eq⟩,
      fun ⟨hy,x,hx,eq⟩ => ⟨x,⟨hx,show t x ∈ P from eq.symm ▸ hy⟩,eq⟩⟩
  have f : {v ∈ P ∩ t ⁻¹' P | t v = 0} = {v ∈ P | t v = 0} := by
    ext v
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,show t v ∈ P from h.2.symm ▸ zero hp⟩,h.2⟩⟩
  rw [e,f] at h
  unfold grow stay
  linarith only [h,H.nullity hp,modular hp (H.image hp)]

omit [Fintype J] in
lemma contact_gain (hp : Named P) (hz : Named B) (keep : MapsTo t B B) :
    rank (P ∩ B) + rank (P ∩ B) ≤ rank (grow t P ∩ B) + rank (stay t P ∩ B) := by
  rw [← H.balance (cap hp hz)]
  apply add_le_add
  · apply mono (sum (cap hp hz) (H.image (cap hp hz))) (cap (sum hp (H.image hp)) hz)
    rintro _ ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨⟨_,hu.1,_,⟨v,hv.1,rfl⟩,rfl⟩,add hz hu.2 (keep hv.2)⟩
  exact mono (cap (cap hp hz) (H.preimage (cap hp hz))) (cap (cap hp (H.preimage hp)) hz)
    (fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩)

theorem exchange (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S)) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ j, Named (W j)) (keep : ∀ j, MapsTo t (W j) (W j)) (hp : Named P) :
    value u b W (grow t P) + value u b W (stay t P) ≤ value u b W P + value u b W P :=
  compare u b W hb (H.balance hp) (fun j => H.contact_gain hp (hw j) (keep j))

end Transport

theorem invariant (A : Arity S I) (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S))
    (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, Named (W j)) :
    ∃ P, A.has P ∧ (∀ Q, A.has Q → value u b W P ≤ value u b W Q) ∧
      (∀ Q, A.has Q → value u b W Q ≤ value u b W P → Q ⊆ P) ∧
      ∀ t, Transport A t → (∀ j, MapsTo t (W j) (W j)) → MapsTo t P P := by
  obtain ⟨P,hp,least,greatest⟩ := largest u b W hb hw A
  refine ⟨P,hp,least,greatest,?_⟩
  intro t H keep v hv
  have h := H.exchange u b W hb hw keep (A.named hp)
  have e : value u b W P ≤ value u b W (stay t P) := least _ (A.inf hp (H.pull hp))
  have g : value u b W (grow t P) ≤ value u b W P := by linarith only [h,e]
  exact greatest _ (A.sup hp (H.push hp)) g ⟨0,zero (A.named hp),_,⟨v,hv,rfl⟩,zero_add _⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.Transport.balance
#print axioms Graviterra.ColumnMinimum.Transport.contact_gain
#print axioms Graviterra.ColumnMinimum.Transport.exchange
#print axioms Graviterra.ColumnMinimum.invariant

end
end ColumnMinimumTransport

section ColumnMinimumDiagram

/-!
# Graviterra — invariant minimization on the actual closed old diagram

The weighted minimum is attained on an old relation stable under every
old graph map preserving the targets. Rational linearity supplies sums.
Rank closure of the old diagram supplies literal meets and limits.
Transport uses graph images, inverse images and the arithmetic
rank-nullity identity. No structural assumption about invariant relations
is made.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ScalarTerms
variable {S : Hat.System} {D : Old (Space S)} {T X : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem commute (h : ScalarTable.Preserves D X) (ht : D.has (ScalarTerms.graph T))
    (x : Space S) : T (X x) = X (T x) :=
  h ht (ScalarLift.pair x (T x)) rfl

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (lin : WithLinear D ℚ)

def arity (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (lin : WithLinear D ℚ) (I : Type) [Fintype I] : Arity S I where
  has := D.has
  named h := hd h
  full := D.full
  inf := D.cap
  sup := ScalarMatrixRules.sum lin
  closed h a := cl h a

theorem transport (ht : D.has (ScalarTerms.graph T)) :
    Transport (arity hd cl lin I) (ScalarTable.act T I) where
  push h := ScalarMatrixRules.map_image (ScalarTable.act_has ht) h
  pull h := ScalarMatrixRules.map_preimage (ScalarTable.act_has ht) h
  image h := ScalarMatrixRules.map_image (ScalarTable.act_has (hd ht)) h
  preimage h := ScalarMatrixRules.map_preimage (ScalarTable.act_has (hd ht)) h
  nullity h := ScalarTable.nullity (Hat.ranks S) (ScalarTable.act_has (hd ht)) h

include hd cl lin

theorem weighted (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S))
    (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, (ambient S).alg.has (W j)) :
    ∃ P, D.has P ∧ (∀ Q, D.has Q → value u b W P ≤ value u b W Q) ∧
      (∀ Q, D.has Q → value u b W Q ≤ value u b W P → Q ⊆ P) ∧
      ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
        (∀ j, ∀ v ∈ W j, T ∘ v ∈ W j) → ∀ v ∈ P, T ∘ v ∈ P := by
  obtain ⟨P,hp,m,g,k⟩ := invariant (arity hd cl lin I) u b W hb hw
  refine ⟨P,hp,m,g,?_⟩
  intro T h t v hv
  exact k _ (transport hd cl lin h) (fun j _ a => t j _ a) hv

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.commute
#print axioms Graviterra.ColumnMinimum.arity
#print axioms Graviterra.ColumnMinimum.transport
#print axioms Graviterra.ColumnMinimum.weighted

end
end ColumnMinimumDiagram

section ColumnMinimum

/-!
# Graviterra — reducing the power-column test to invariant old relations

For one arithmetic operator and each finite arity, the worst old
relation exists. It is stable under every old graph map commuting with
the operator. For an operator preserving the old diagram all old graph
maps commute automatically. Thus both the unit test and the test on the
smaller class of relations stable under all maps suffice.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Function Hat ScalarTerms ScalarIteration
variable {S : Hat.System} {D : Old (Space S)} {T X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]

def cost (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :=
  Hat.rank P - ((n:ℝ)+1) * Hat.rank (list X P)

omit [Fintype J] in
theorem list_stable (eq : ∀ x, T (X x) = X (T x))
    {v : Index n J → Space S} (h : v ∈ list X univ) : T ∘ v ∈ list X univ := by
  refine ⟨mem_univ _,(ScalarTable.res_zero _ _ _ _).mpr ?_⟩
  intro i
  exact (congrArg T ((ScalarTable.res_zero _ _ _ _).mp h.2 i)).trans (eq _)

omit [Fintype J] in
lemma cost_eq (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :
    cost X P = value 1 (fun _ : Unit => (n:ℝ)+1) (fun _ => list X univ) P := by
  have e : P ∩ list X univ = list X P := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  simp only [cost,value,e,Fintype.sum_unique,one_mul]

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (lin : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))

include hd cl lin hx

theorem worst (n : ℕ) (J : Type) [Fintype J] :
    ∃ P : Set (Index n J → Space S), D.has P ∧
      (∀ Q : Set (Index n J → Space S), D.has Q → cost X P ≤ cost X Q) ∧
      (∀ Q : Set (Index n J → Space S), D.has Q → cost X Q ≤ cost X P → Q ⊆ P) ∧
      ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
        (∀ x, T (X x) = X (T x)) → ∀ v ∈ P, T ∘ v ∈ P := by
  let W : Unit → Set (Index n J → Space S) := fun _ => list X univ
  have hw : ∀ j, (ambient S).alg.has (W j) := fun _ => labeled hx (ambient S).alg.full
  obtain ⟨P,hp,m,g,k⟩ := weighted hd cl lin 1 (fun _ => (n:ℝ)+1) W
    (fun _ => by positivity) hw
  refine ⟨P,hp,?_,?_,fun T h e => k _ h (fun _ _ hv => list_stable e hv)⟩
  · intro Q hq
    rw [cost_eq,cost_eq]
    exact m _ hq
  intro Q hq e
  rw [cost_eq,cost_eq] at e
  exact g _ hq e

theorem density (n : ℕ)
    (check : ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
      (∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
        (∀ x, T (X x) = X (T x)) → ∀ v ∈ P, T ∘ v ∈ P) →
      ((n:ℝ)+1)*Hat.rank (list X P) ≤ Hat.rank P) : Density D X n := by
  intro J _ Q hq
  obtain ⟨P,hp,m,_,k⟩ := worst hd cl lin hx n J
  exact sub_nonneg.mp ((sub_nonneg.mpr (check hp k)).trans (m Q hq))

theorem density_units (n : ℕ)
    (check : ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
      (∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) → Bijective T →
        (∀ x, T (X x) = X (T x)) → ∀ v ∈ P, T ∘ v ∈ P) →
      ((n:ℝ)+1)*Hat.rank (list X P) ≤ Hat.rank P) : Density D X n := by
  apply density hd cl lin hx n
  intro J _ P h k
  exact check h (fun T t _ => k T t)

theorem density_preserves (h : ScalarTable.Preserves D X) (n : ℕ)
    (check : ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
      (∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) → ∀ v ∈ P, T ∘ v ∈ P) →
      ((n:ℝ)+1)*Hat.rank (list X P) ≤ Hat.rank P) : Density D X n := by
  apply density hd cl lin hx n
  intro J _ P hp k
  exact check hp (fun T t => k T t (commute h t))

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.list_stable
#print axioms Graviterra.ColumnMinimum.worst
#print axioms Graviterra.ColumnMinimum.density
#print axioms Graviterra.ColumnMinimum.density_units
#print axioms Graviterra.ColumnMinimum.density_preserves

end
end ColumnMinimum

section ScalarColumnPotential

/-!
# Graviterra — maximum rank defect of a single power column

Index n corresponds to length n+1. We use the greatest minimizer of
rank minus length times contact rank to attain the opposite objective.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ}

def gain (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :=
  ((n:ℝ)+1) * rank (list X P) - rank P

def potential (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  sSup {a : ℝ | ∃ P : Set (Index n Unit → Space S), D.has P ∧ gain X P = a}

theorem column_size (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n J → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) ≤ (Fintype.card J : ℝ) := by
  have a := labeled hx hp
  have eq : rank (list X P) = rank (select first '' list X P) := by
    apply select_rank (ranks S) a
    intro v hv h
    rw [← as_column hv,h]
    funext p
    exact iterate_fixed X.map_zero _
  exact eq.trans_le (bound (ranks S) (image_has (select_has (ambient S).alg _) a))

theorem unit_size (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n Unit → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) ≤ 1 := by
  simpa using column_size hx hp

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd cl l hx

theorem maximizer (n : ℕ) :
    ∃ P : Set (Index n Unit → Space S), D.has P ∧ gain X P = potential D X n ∧
      ∀ Q : Set (Index n Unit → Space S), D.has Q → gain X Q ≤ gain X P := by
  obtain ⟨P,hp,b,_,_⟩ := ColumnMinimum.worst hd cl l hx n Unit
  have h (Q : Set (Index n Unit → Space S)) (hq : D.has Q) : gain X Q ≤ gain X P := by
    simpa only [ColumnMinimum.cost,neg_sub,gain] using neg_le_neg (b _ hq)
  refine ⟨P,hp,?_,h⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨P,hp,rfl⟩,by rintro a ⟨Q,hq,rfl⟩; exact h Q hq⟩

theorem le_potential {P : Set (Index n Unit → Space S)} (hp : D.has P) :
    gain X P ≤ potential D X n := by
  obtain ⟨_,_,e,h⟩ := maximizer hd cl l hx n
  exact (h _ hp).trans_eq e

theorem potential_nonneg (n : ℕ) : 0 ≤ potential D X n := by
  have h := le_potential (n := n) hd cl l hx (bot_has D)
  have eq : rank ({0} : Set (Index n Unit → Space S)) = 0 := (ranks S).empty
  rw [gain,eq,sub_zero] at h
  exact le_trans (mul_nonneg (by positivity)
    (nonneg (ranks S) (labeled hx (hd (bot_has D))))) h

theorem potential_bound (n : ℕ) : potential D X n ≤ (n : ℝ) := by
  obtain ⟨P,hp,e,_⟩ := maximizer hd cl l hx n
  have a := unit_size hx (hd hp)
  have b : rank (list X P) ≤ rank P :=
    mono (ranks S) (labeled hx (hd hp)) (hd hp) (fun _ h => h.1)
  rw [← e,gain,add_mul,one_mul]
  linarith only [b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)]

theorem potential_zero : potential D X 0 = 0 :=
  le_antisymm (by simpa using potential_bound hd cl l hx 0)
    (potential_nonneg hd cl l hx _)

#print axioms column_size
#print axioms maximizer
#print axioms le_potential
#print axioms potential_nonneg
#print axioms potential_bound
#print axioms potential_zero

end Graviterra.ScalarIteration
end

end ScalarColumnPotential

section ScalarColumnConvex

/-!
# Graviterra — convexity from two overlapping windows

Dropping the last entry saves the rank of its fibre. Adding a new
entry to a translated copy costs at most the same rank. The change
in the column reward has opposite signs in the two comparisons.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ}

theorem before (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index (n+1) J → Space S)} (hp : (ambient S).alg.has P) :
    gain X P - gain X (select prev '' P) ≤ rank (list X P) - rank (fibre P) := by
  have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  have a := mul_le_mul_of_nonneg_left (prefix_rank hx hp)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [gain,gain,Nat.cast_succ,add_mul,one_mul]
  linarith only [a,eq]

theorem after (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) {P : Set (Index n J → Space S)} (hp : D.has P) :
    rank (list X P) - rank (fibre P) ≤ gain X (window P) - gain X P := by
  have a := mul_le_mul_of_nonneg_left (more_lists hd hx hp keep)
    (show 0 ≤ (n:ℝ)+1+1 by positivity)
  rw [gain,gain,Nat.cast_succ]
  linarith only [a,window_budget (hd hp),smaller_fibre (hd hp)]

def slope (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  potential D X (n+1) - potential D X n

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl l hx

theorem upper_slope {P : Set (Index (n+1) Unit → Space S)}
    (hp : D.has P) (e : gain X P = potential D X (n+1)) :
    slope D X n ≤ rank (list X P) - rank (fibre P) := by
  have h := le_potential hd cl l hx (ScalarMatrixRules.map_image (select_has D prev) hp)
  rw [slope,← e]
  exact (sub_le_sub_left h _).trans (before hx (hd hp))

theorem slope_bound (n : ℕ) : slope D X n ≤ 1 := by
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx (n+1)
  exact (upper_slope hd cl l hx hp e).trans ((sub_le_self _
    (nonneg (ranks S) (fibre_has (hd hp)))).trans (unit_size hx (hd hp)))

include keep
theorem lower_slope {P : Set (Index n Unit → Space S)}
    (hp : D.has P) (e : gain X P = potential D X n) :
    rank (list X P) - rank (fibre P) ≤ slope D X n := by
  rw [slope,← e]
  exact (after hd hx keep hp).trans (sub_le_sub (le_potential hd cl l hx (old_window hp)) le_rfl)

theorem convex : Monotone (slope D X) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx (n+1)
  exact (upper_slope hd cl l hx hp e).trans (lower_slope hd cl l hx keep hp e)

theorem slope_nonneg (n : ℕ) : 0 ≤ slope D X n := by
  refine le_trans ?_ (convex hd cl l hx keep (Nat.zero_le n))
  rw [slope,potential_zero hd cl l hx,sub_zero]
  exact potential_nonneg hd cl l hx _

theorem increasing : Monotone (potential D X) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (slope_nonneg hd cl l hx keep n)

#print axioms before
#print axioms after
#print axioms slope_bound
#print axioms convex
#print axioms slope_nonneg
#print axioms increasing

end Graviterra.ScalarIteration
end

end ScalarColumnConvex

section ScalarColumnWidth

/-!
# Graviterra — it suffices to test one initial vector

Peel off a coordinate at a time, projecting both the old relation
and its actual trajectories. The projected trajectories need only
be contained in the trajectories of the projection.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ} {P : Set (Index n J → Space S)}

def lane (j : J) : Index n Unit → Index n J := fun p => (p.1,j)

omit [Fintype J] in
theorem lane_subset (j : J) : select (lane j) '' list X P ⊆ list X (select (lane j) '' P) := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv.1,rfl⟩,(res_zero _ _ _ _).mpr fun p => (res_zero _ _ _ _).mp hv.2 (p.1,j)⟩

theorem lane_gain (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) (j : J) :
    gain X P ≤ gain X (select (lane j) '' P) + gain X (part (select (lane j)) P) := by
  have f := select_has (ambient S).alg (lane (n := n) j)
  have b : part (select (lane j)) (list X P) = list X (part (select (lane j)) P) := by
    ext v
    exact and_right_comm
  have c : rank (select (lane j) '' list X P) ≤ rank (list X (select (lane j) '' P)) :=
    mono (ranks S) (image_has f (labeled hx hp))
      (labeled hx (image_has f hp)) (lane_subset j)
  have d : rank (list X P) = rank (select (lane j) '' list X P) +
      rank (part (select (lane j)) (list X P)) := nullity (ranks S) f (labeled hx hp)
  have e : rank P = rank (select (lane j) '' P) + rank (part (select (lane j)) P) :=
    nullity (ranks S) f hp
  unfold gain
  rw [d,b,e,mul_add]
  linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ (n:ℝ)+1 by positivity)]

variable (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd hx

theorem width (a : ℝ)
    (upper : ∀ Q : Set (Index n Unit → Space S), D.has Q → gain X Q ≤ a)
    (hp : D.has P) : gain X P ≤ (Fintype.card J : ℝ) * a := by
  classical
  suffices ∀ s : Finset J, ∀ Q : Set (Index n J → Space S), D.has Q →
      (∀ v ∈ Q, ∀ j ∉ s, select (lane j) v = 0) → gain X Q ≤ (s.card:ℝ)*a by
    exact this Finset.univ P hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q hq zero
    have eq : Q = {0} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero (hd hq)))
      intro v hv
      exact funext fun p => congrFun (zero v hv p.2 (by simp)) (p.1,())
    have e : list X Q = Q := by
      rw [eq]
      exact Subset.antisymm (fun _ h => h.1)
        (singleton_subset_iff.mpr ⟨rfl,(residual prev next X).map_zero⟩)
    have z : rank Q = 0 := by rw [eq]; exact (ranks S).empty
    rw [gain,e,z,mul_zero,sub_zero,Finset.card_empty,Nat.cast_zero,zero_mul]
  | @insert j s hj ih =>
    intro Q hq zero
    have f := select_has D (lane (n := n) j)
    have cut : D.has (part (select (lane j)) Q) :=
      D.cap hq (ScalarMatrixRules.map_preimage f (bot_has D))
    have b := ih _ cut (by
      intro v hv k hk
      by_cases e : k = j
      · subst k; exact hv.2
      exact zero v hv.1 k (by simp [e,hk]))
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (lane_gain hx (hd hq) j).trans (add_le_add (upper _ (ScalarMatrixRules.map_image f hq)) b)

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
include cl l

theorem gain_bound (hp : D.has P) : gain X P ≤ (Fintype.card J : ℝ) * potential D X n :=
  width hd hx _ (fun _ h => le_potential hd cl l hx h) hp

theorem passing : Density D X n ↔ potential D X n = 0 := by
  constructor
  · intro h
    obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
    exact le_antisymm (e.symm.trans_le (sub_nonpos.mpr (h hp))) (potential_nonneg hd cl l hx n)
  intro e J _ P hp
  apply sub_nonpos.mp
  exact (gain_bound hd hx cl l hp).trans_eq (by rw [e,mul_zero])

theorem single_test : Density D X n ↔
    ∀ Q : Set (Index n Unit → Space S), D.has Q → ((n:ℝ)+1) * rank (list X Q) ≤ rank Q := by
  refine ⟨fun h _ hp => h hp,?_⟩
  intro h
  apply (passing hd hx cl l).mpr
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
  exact le_antisymm (e.symm.trans_le (sub_nonpos.mpr (h _ hp))) (potential_nonneg hd cl l hx n)

#print axioms lane_gain
#print axioms width
#print axioms gain_bound
#print axioms passing
#print axioms single_test

end Graviterra.ScalarIteration
end

end ScalarColumnWidth

section ScalarColumnCopies

/-!
# Graviterra — exact amplification by independent copies

An old product of one-column maximizers attains the upper bound for
every width, even when other old predicates may couple all the lanes.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ} {Q : Set (Index n Unit → Space S)}

def copies (Q : Set (Index n Unit → Space S)) (s : Finset J) :=
  {v : Index n J → Space S | ∀ j : J, (j ∈ s → select (lane j) v ∈ Q) ∧
    (j ∉ s → select (lane j) v = 0)}

theorem copies_old (hq : D.has Q) (s : Finset J) : D.has (copies Q s) := by
  refine D.all (fun j : J => {v : Index n J → Space S |
    (j ∈ s → select (lane j) v ∈ Q) ∧ (j ∉ s → select (lane j) v = 0)}) ?_
  intro j
  by_cases h : j ∈ s
  · simp only [h,not_true_eq_false,forall_const,IsEmpty.forall_iff,and_true]
    exact D.pull (lane j) hq
  simp only [h,not_false_eq_true,forall_const,IsEmpty.forall_iff,true_and]
  exact D.pull (lane j) (bot_has D)

omit [Fintype J] in
theorem copies_image [DecidableEq J] (hq : (ambient S).alg.has Q) (s : Finset J) (j : J) :
    select (lane j) '' copies Q (insert j s) = Q := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr (fun _ hv => (hv j).1 (Finset.mem_insert_self _ _))
  intro v hv
  let w : Index n J → Space S := fun p => if p.2 = j then v (p.1,()) else 0
  have eq : select (lane j) w = v := by funext p; simp [w,select,lane]
  refine ⟨w,?_,eq⟩
  intro k
  by_cases h : k = j
  · subst k
    exact ⟨fun _ => by rw [eq]; exact hv,fun hn => (hn (Finset.mem_insert_self _ _)).elim⟩
  have e : select (lane k) w = 0 := by funext p; simp [w,select,lane,h]
  exact ⟨fun _ => by rw [e]; exact (ambient S).zero hq,fun _ => e⟩

omit [Fintype J] in
theorem copies_kernel [DecidableEq J] (hq : (ambient S).alg.has Q) {s : Finset J}
    {j : J} (hj : j ∉ s) : part (select (lane j)) (copies Q (insert j s)) = copies Q s := by
  ext v
  constructor
  · intro h k
    refine ⟨fun e => (h.1 k).1 (Finset.mem_insert_of_mem e),?_⟩
    intro hk
    by_cases e : k = j
    · subst k; exact h.2
    exact (h.1 k).2 (by simp [e,hk])
  intro h
  refine ⟨?_,(h j).2 hj⟩
  intro k
  refine ⟨?_,fun e => (h k).2 (fun a => e (Finset.mem_insert_of_mem a))⟩
  intro e
  rcases Finset.mem_insert.mp e with rfl|hks
  · rw [(h _).2 hj]; exact (ambient S).zero hq
  exact (h k).1 hks

theorem copies_rank (hq : (ambient S).alg.has Q) (s : Finset J) :
    rank (copies Q s) = (s.card : ℝ) * rank Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have eq : copies Q (∅ : Finset J) = {0} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero (copies_old hq _)))
      intro v hv
      exact funext fun p => congrFun ((hv p.2).2 (by simp)) (p.1,())
    rw [eq,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact (ranks S).empty
  | @insert j s hj ih =>
    have eq : rank (copies Q (insert j s)) = rank (select (lane j) '' copies Q (insert j s)) +
        rank (part (select (lane j)) (copies Q (insert j s))) :=
      nullity (ranks S) (select_has (ambient S).alg _) (copies_old hq _)
    rw [eq,copies_image hq,copies_kernel hq hj,ih,Finset.card_insert_of_notMem hj,
      Nat.cast_succ,add_mul,one_mul,add_comm]

omit [Fintype J] in
theorem copies_list (s : Finset J) : list X (copies Q s) = copies (list X Q) s := by
  ext v
  constructor
  · intro h j
    exact ⟨fun e => ⟨(h.1 j).1 e,(res_zero _ _ _ _).mpr fun p =>
      (res_zero _ _ _ _).mp h.2 (p.1,j)⟩,(h.1 j).2⟩
  intro h
  refine ⟨fun j => ⟨fun e => ((h j).1 e).1,(h j).2⟩,(res_zero _ _ _ _).mpr ?_⟩
  intro p
  by_cases e : p.2 ∈ s
  · exact (res_zero _ _ _ _).mp ((h p.2).1 e).2 (p.1,())
  exact (congrFun ((h p.2).2 e) (p.1.succ,())).trans
    ((congrArg X (congrFun ((h p.2).2 e) (p.1.castSucc,()))).trans X.map_zero).symm

theorem sharp_width [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
    (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (J : Type) [Fintype J] (n : ℕ) :
    IsGreatest {a : ℝ | ∃ P : Set (Index n J → Space S), D.has P ∧ gain X P = a}
      ((Fintype.card J : ℝ) * potential D X n) := by
  obtain ⟨Q,hq,e,_⟩ := maximizer hd cl l hx n
  refine ⟨⟨_,copies_old hq Finset.univ,?_⟩,?_⟩
  · rw [← e,gain,gain,copies_list,copies_rank (labeled hx (hd hq)),copies_rank (hd hq),
      Finset.card_univ,mul_sub,mul_left_comm]
  rintro _ ⟨P,hp,rfl⟩
  exact gain_bound hd hx cl l hp

#print axioms copies_old
#print axioms copies_rank
#print axioms copies_list
#print axioms sharp_width

end Graviterra.ScalarIteration
end

end ScalarColumnCopies

section ScalarColumnDistribution

/-!
# Graviterra — the degree distribution of an old-preserving operator

This distribution and its characterization require no decomposition
into simple pieces. It is defined by ranks in the marked geometry.
It lies wholly at infinity exactly for the avoiding operators.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain

namespace DegreeLaw

theorem all_infinite (p : DegreeLaw) : p.infinity = 1 ↔ ∀ n, p.mass n = 0 := by
  constructor
  · intro e n
    have le := p.total.summable.sum_le_tsum {n} (fun i _ => p.finite_nonneg i)
    rw [Finset.sum_singleton,p.total.tsum_eq,e,sub_self] at le
    exact le_antisymm le (p.finite_nonneg n)
  intro h
  have e := p.total
  rw [funext h] at e
  exact (sub_eq_zero.mp (e.unique hasSum_zero)).symm

theorem infinity_iff (p : DegreeLaw) : p.infinity = 1 ↔ ∀ n, p.transform n = 0 := by
  rw [all_infinite]
  constructor
  · intro h n; simp [transform,h]
  intro h n
  cases n with
  | zero => rw [mass_zero,h]
  | succ k => simp only [mass_succ,h,sub_self]

theorem no_mass (p : DegreeLaw) (n : ℕ) :
    p.transform n = 0 ↔ ∀ k < n, p.mass k = 0 := by
  unfold transform
  rw [Finset.sum_eq_zero_iff_of_nonneg (by
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hi).le))
      (p.finite_nonneg i))]
  constructor
  · intro h k hk
    exact (mul_eq_zero.mp (h k (Finset.mem_range.mpr hk))).resolve_left
      (sub_pos.mpr (Nat.cast_lt.mpr hk)).ne'
  exact fun h k hk => by rw [h k (Finset.mem_range.mp hk),mul_zero]

end DegreeLaw

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X : Space S →+ Space S} {n : ℕ}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

def distribution : DegreeLaw := DegreeLaw.ofSlopes (slope D X)
  (slope_nonneg hd cl l hx keep) (convex hd cl l hx keep) (slope_bound hd cl l hx)

include hd cl l hx keep

theorem representation : (distribution hd cl l hx keep).transform = potential D X :=
  DegreeLaw.recover _ _ _ _ _ (potential_zero hd cl l hx) (fun _ => rfl)

theorem unique_law : ∃! p : DegreeLaw, p.transform = potential D X :=
  ⟨_,representation hd cl l hx keep,fun _ e =>
    DegreeLaw.injective (e.trans (representation hd cl l hx keep).symm)⟩

theorem distribution_width (J : Type) [Fintype J] (n : ℕ) :
    IsGreatest {a : ℝ | ∃ P : Set (Index n J → Space S), D.has P ∧ gain X P = a}
      ((Fintype.card J : ℝ) * (distribution hd cl l hx keep).transform n) := by
  rw [representation]
  exact sharp_width hd cl l hx J n

theorem length_iff :
    Density D X n ↔ ∀ k < n, (distribution hd cl l hx keep).mass k = 0 := by
  rw [← DegreeLaw.no_mass,representation,passing hd hx cl l]

theorem avoidance_iff :
    Avoids D X ↔ (distribution hd cl l hx keep).infinity = 1 := by
  rw [← all_iff hd cl l hx keep,DegreeLaw.infinity_iff,representation]
  exact forall_congr' fun _ => passing hd hx cl l

#print axioms DegreeLaw.infinity_iff
#print axioms DegreeLaw.no_mass
#print axioms representation
#print axioms unique_law
#print axioms distribution_width
#print axioms length_iff
#print axioms avoidance_iff

end Graviterra.ScalarIteration
end

end ScalarColumnDistribution

section ScalarLocalTest

/-!
# Graviterra — predicting an operator from one tuple modulo an old predicate

At a nonzero class v mod Z, consider all old endomorphisms that send v
into Z. They also send Xv into Z precisely when there is an old linear
relation that predicts Xv from v, with uniqueness modulo Z. This detects
exactly the failure of avoidance.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {J : Type} [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {X : Space S →+ Space S}

def Predicts (D : Old (Space S)) (Z : Set (J → Space S)) (v : J → Space S)
    (X : Space S →+ Space S) : Prop :=
  ∀ T : Module.End ℚ (Space S), EndPreserves D T → T ∘ v ∈ Z → T ∘ (X ∘ v) ∈ Z

omit [Fintype J] in
theorem of_old_relation {I : Type} [Fintype I] {P : Set (I → Space S)}
    (hp : D.has P) (i o : J → I)
    (det : ∀ x ∈ P, select i x ∈ Z → select o x ∈ Z)
    {x : I → Space S} (hx : x ∈ P) (he : select o x = X ∘ select i x) :
    Predicts D Z (select i x) X := by
  intro T ht h
  rw [← he]
  exact det _ (ht hp x hx) h

def relation (D : Old (Space S)) (v : J → Space S) (X : Space S →+ Space S) :=
  {w | ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧
    T ∘ Sum.elim v (X ∘ v) = w}

omit [Fintype J] in
theorem Predicts.deterministic (h : Predicts D Z v X) :
    restrictInput (relation D v X) Sum.inl Z ⊆ restrictInput (relation D v X) Sum.inr Z := by
  rintro w ⟨⟨T,ht,rfl⟩,hv⟩
  exact ⟨⟨T,ht,rfl⟩,h _ ht hv⟩

variable (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D)
include hd l cl

theorem relation_old (v : J → Space S) (X : Space S →+ Space S) :
    D.has (relation D v X) :=
  Reconstruction.orbit hd cl l _

theorem vanishes (hz : D.has Z) (a : Avoids D X) (h : Predicts D Z v X) : v ∈ Z := by
  refine a (relation_old hd l cl v X) hz Sum.inl Sum.inr ?_
    (Sum.elim v (X ∘ v)) ⟨LinearMap.id,?_,rfl⟩ rfl
  · exact fun _ hw hi => (h.deterministic ⟨hw,hi⟩).2
  exact fun {_} [_] {_} _ _ hv => hv

theorem criterion : Avoids D X ↔
    ∀ {L : Type} [Fintype L] {P : Set (L → Space S)}, D.has P →
      ∀ w, Predicts D P w X → w ∈ P := by
  refine ⟨fun a {_} [_] {_} hp _ => vanishes hd l cl hp a,?_⟩
  intro h I J _ _ P Z hp hz i o det v hv he
  exact h hz _ (of_old_relation hp i o det hv he)

#print axioms of_old_relation
#print axioms Predicts.deterministic
#print axioms relation_old
#print axioms vanishes
#print axioms criterion

end Graviterra.ScalarLocal
end

end ScalarLocalTest

section ScalarNormalizer

/-!
# Graviterra — involutions and normalized reduced subrings

Everything here is internal ring arithmetic. There is no need for an
inverse for each nonzero element of the normalized subring. Excluding
square-zero elements is enough. The ambient additive group need only
have no two-torsion.
-/

namespace Graviterra.Normalizer

variable {R : Type*} [Ring R] {E D : Subring R} {p n a : R}

def Reduced (D : Subring R) : Prop := ∀ x ∈ D, x*x = 0 → x = 0

def Stable (E D : Subring R) : Prop :=
  ∀ g ∈ E, g*g = 1 → ∀ x ∈ D, g*x*g ∈ D

def NoTwo (R : Type*) [Ring R] : Prop := ∀ x : R, x+x = 0 → x = 0

structure Cross (E : Subring R) (p n : R) : Prop where
  diag : p ∈ E
  elem : n ∈ E
  proj : p*p = p
  out : p*n = n
  back : n*p = 0

variable (C : Cross E p n)
include C

lemma Cross.zero : n*n = 0 := by
  calc
    n*n = n*(p*n) := congrArg (n * ·) C.out.symm
    _ = 0 := by rw [← mul_assoc,C.back,zero_mul]

def reflection (p : R) := p+p-1

lemma Cross.reflect : reflection p ∈ E :=
  E.sub_mem (E.add_mem C.diag C.diag) E.one_mem

lemma Cross.square : reflection p * reflection p = 1 := by
  simp only [reflection,sub_mul,add_mul,mul_sub,mul_add,C.proj,mul_one,one_mul]
  abel

lemma Cross.left : reflection p * n = n := by
  rw [reflection,sub_mul,add_mul,one_mul,C.out,add_sub_cancel_right]

lemma Cross.right : n * reflection p = -n := by
  rw [reflection,mul_sub,mul_add,mul_one,C.back,zero_add,zero_sub]

lemma Cross.plus : (reflection p + n) * (reflection p + n) = 1 := by
  rw [add_mul,mul_add,mul_add,C.square,C.left,C.right,C.zero]
  abel

lemma Cross.minus : (reflection p - n) * (reflection p - n) = 1 := by
  rw [sub_mul,mul_sub,mul_sub,C.square,C.left,C.right,C.zero]
  abel

lemma Cross.central (fixed : ∀ g ∈ E, g*g = 1 → Commute a g) : Commute a n := by
  have f := fixed (reflection p) C.reflect C.square
  have g := fixed _ (E.add_mem C.reflect C.elem) C.plus
  have h := g.eq
  rw [mul_add,add_mul,f.eq] at h
  exact add_left_cancel h

lemma Cross.conj (h : Stable E D) (ha : a ∈ D) :
    (1+n)*a*(1-n) ∈ D ∧ (1-n)*a*(1+n) ∈ D := by
  have H := h _ C.reflect C.square a ha
  have m := h _ (E.sub_mem C.reflect C.elem) C.minus _ H
  have t := h _ (E.add_mem C.reflect C.elem) C.plus _ H
  rw [← mul_assoc,← mul_assoc,sub_mul,C.square,C.right,sub_neg_eq_add,mul_assoc,
    mul_sub,C.square,C.left] at m
  rw [← mul_assoc,← mul_assoc,add_mul,C.square,C.right,← sub_eq_add_neg,mul_assoc,
    mul_add,C.square,C.left] at t
  exact ⟨m,t⟩
omit C in
lemma eliminate (t : NoTwo R) (d : Reduced D) {x : R} (hx : x+x ∈ D)
    (h : x*x = 0) : x = 0 := by
  apply t
  apply d _ hx
  simp only [add_mul,mul_add,h,zero_add]

lemma Cross.sandwich (t : NoTwo R) (d : Reduced D) (h : Stable E D) (ha : a ∈ D) :
    n*a*n = 0 := by
  obtain ⟨hp,hm⟩ := C.conj h ha
  apply eliminate t d
  · have e : n*a*n + n*a*n = a+a - ((1+n)*a*(1-n) + (1-n)*a*(1+n)) := by
      noncomm_ring
    rw [e]
    exact D.sub_mem (D.add_mem ha ha) (D.add_mem hp hm)
  rw [← mul_assoc,← mul_assoc,mul_assoc (n*a),C.zero,mul_zero,zero_mul,zero_mul]

theorem Cross.commutes (t : NoTwo R) (d : Reduced D) (h : Stable E D) (ha : a ∈ D) :
    Commute a n := by
  obtain ⟨hp,hm⟩ := C.conj h ha
  have eq : n*a-a*n = 0 := by
    apply eliminate t d
    · have e : n*a-a*n + (n*a-a*n) = (1+n)*a*(1-n) - (1-n)*a*(1+n) := by
        noncomm_ring
      rw [e]
      exact D.sub_mem hp hm
    have hh := C.sandwich t d h ha
    have hy := C.sandwich t d h (D.mul_mem ha ha)
    rw [sub_mul,mul_sub,mul_sub,← mul_assoc,hh,zero_mul,← mul_assoc,mul_assoc n a,hy,
      ← mul_assoc,mul_assoc a n,C.zero,mul_zero,zero_mul,← mul_assoc,mul_assoc a n,
      mul_assoc a,hh,mul_zero]
    abel
  exact (sub_eq_zero.mp eq).symm

#print axioms Cross.central
#print axioms Cross.conj
#print axioms Cross.sandwich
#print axioms Cross.commutes

end Graviterra.Normalizer

end ScalarNormalizer
