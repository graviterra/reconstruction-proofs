module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TetraStereo.Gaussian.Part00
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part06

@[expose] public section

section HatDoubleGeometry

/-!
# Graviterra — doubling a ranked geometry without changing rank

Each predicate is tested on each component separately. Diagonal pullback
recovers the original predicate exactly, so it defines the transported
rank and transports the independent readouts even for arbitrary families.
-/

noncomputable section
namespace Graviterra.Hat.Double

open Function Set Cardinal ScalarWitness ScalarExchange
open scoped Cardinal

variable {V I J : Type} {κ : Cardinal.{0}}

def square (K : Set V) : Set (V × V) := {x | x.1 ∈ K ∧ x.2 ∈ K}

def both (P : Set (I → V)) : Set (I → V × V) := {v | onBoth P v}

def diag (K : Set (V × V)) : Set V := {x | (x,x) ∈ K}

def diagonal (P : Set (I → V × V)) : Set (I → V) :=
  {u | (fun i => (u i,u i)) ∈ P}

lemma diag_square (K : Set V) : diag (square K) = K := by
  ext x
  exact and_self_iff

lemma diagonal_both (P : Set (I → V)) : diagonal (both P) = P := by
  ext u
  exact and_self_iff

lemma square_mono (K L : Set V) : square K ⊆ square L ↔ K ⊆ L :=
  ⟨fun h x hx => (show (x,x) ∈ square L from h ⟨hx,hx⟩).1,
   fun h _ hx => ⟨h hx.1,h hx.2⟩⟩

lemma square_inter (K L : Set V) : square (K ∩ L) = square K ∩ square L := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h =>
    ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

lemma both_inter (P Q : Set (I → V)) : both (P ∩ Q) = both P ∩ both Q := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h =>
    ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

lemma both_full : both (Set.univ : Set (I → V)) = Set.univ :=
  eq_univ_of_forall fun _ => ⟨trivial,trivial⟩

lemma both_box (K : J → Set V) : both (box K) = box (fun j => square (K j)) := by
  ext u
  exact ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩

lemma both_image (P : Set (I → V)) (f : J → I) :
    both ((fun u => u ∘ f) '' P) = (fun u => u ∘ f) '' both P := by
  ext v
  constructor
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨fun i => (x i,y i),⟨hx,hy⟩,funext fun j => Prod.ext (congrFun ex j) (congrFun ey j)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨⟨_,hx.1,rfl⟩,⟨_,hx.2,rfl⟩⟩

lemma both_left (P : Set (I ⊕ J → V)) : both (left P) = left (both P) :=
  both_image P Sum.inl

lemma both_right (P : Set (I ⊕ J → V)) : both (right P) = right (both P) :=
  both_image P Sum.inr

lemma plug_apply (f : V × V → V) (u : I → V × V) (x : V × V) :
    f ∘ plug u x = plug (f ∘ u) (f x) := by
  ext i
  cases i <;> rfl

variable [AddCommGroup V]

lemma both_vert (P : Set (Option I → V)) : square (vert P) = vert (both P) := by
  ext x
  change plug 0 x.1 ∈ P ∧ plug 0 x.2 ∈ P ↔
    Prod.fst ∘ plug 0 x ∈ P ∧ Prod.snd ∘ plug 0 x ∈ P
  rw [plug_apply,plug_apply]
  rfl

lemma both_kernel (P : Set (I ⊕ J → V)) : both (kernel P) = kernel (both P) := by
  ext u
  have e (f : V × V → V) (hf : f 0 = 0) :
      f ∘ Sum.elim (0 : I → V × V) u = Sum.elim (0 : I → V) (f ∘ u) := by
    ext i
    cases i
    · exact hf
    rfl
  unfold kernel both onBoth
  simp only [mem_ofPred_eq,e Prod.fst rfl,e Prod.snd rfl]

lemma both_probe (K : Set V) (P : J → Set (Option I → V)) :
    both (probe K P) = probe (square K) (fun j => both (P j)) := by
  ext z
  unfold both probe onBoth square
  simp only [mem_ofPred_eq,plug_apply,comp_apply,Prod.fst_add,Prod.snd_add]
  exact ⟨fun h j => ⟨⟨(h.1 j).1,(h.2 j).1⟩,⟨(h.1 j).2,(h.2 j).2⟩⟩,
    fun h => ⟨fun j => ⟨(h j).1.1,(h j).2.1⟩,fun j => ⟨(h j).1.2,(h j).2.2⟩⟩⟩

variable (G : Geometry V κ)

def unary (K : Set (V × V)) : Prop := ∃ L, G.unary L ∧ square L = K
def label (P : Set (I → V × V)) : Prop := ∃ Q, G.label Q ∧ both Q = P

lemma unary_infs (A : Set (Set (V × V))) (h : ∀ K ∈ A, unary G K) : unary G (⋂₀ A) := by
  choose L hl he using fun K : A => h K.val K.property
  refine ⟨⋂₀ range L,G.infs _ ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hl i
  ext x
  constructor
  · intro hx
    apply mem_sInter.mpr
    intro K hK
    let i : A := ⟨K,hK⟩
    change x ∈ i.val
    rw [← he i]
    exact ⟨mem_sInter.mp hx.1 _ (mem_range_self i),mem_sInter.mp hx.2 _ (mem_range_self i)⟩
  intro hx
  have hv (i : A) : x ∈ square (L i) := by rw [he]; exact mem_sInter.mp hx _ i.property
  constructor
  · apply mem_sInter.mpr
    rintro _ ⟨i,rfl⟩
    exact (hv i).1
  apply mem_sInter.mpr
  rintro _ ⟨i,rfl⟩
  exact (hv i).2

def geometry : Geometry (V × V) κ where
  unary := unary G
  label := label G
  r K := G.r (diag K)
  d P := G.d (diagonal P)
  strict := by
    rintro _ _ ⟨K,hk,rfl⟩ ⟨L,hl,rfl⟩ h ne
    rw [diag_square,diag_square]
    exact G.strict hk hl ((square_mono _ _).mp h) (fun e => ne (congrArg square e))
  meet := by
    rintro _ _ ⟨K,hk,rfl⟩ ⟨L,hl,rfl⟩
    exact ⟨_,G.meet hk hl,square_inter _ _⟩
  infs := unary_infs G
  full := ⟨_,G.full,both_full⟩
  vertical := by
    rintro _ _ _ ⟨P,hp,rfl⟩
    exact ⟨_,G.vertical hp,both_vert _⟩
  probe_ok := by
    rintro I J _ _ _ Q ⟨K,hk,rfl⟩ hq
    choose P hp he using hq
    exact ⟨_,G.probe_ok hk hp,(both_probe K P).trans (by rw [show (fun j => both (P j)) = Q
      from funext he])⟩
  projection := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    exact ⟨_,G.projection hp,both_right _⟩
  product := by
    intro J _ X hx
    choose K hk he using hx
    rw [← show (fun j => square (K j)) = X from funext he,← both_box,diagonal_both]
    simp only [diag_square]
    exact G.product K hk
  nullity := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← both_left,← both_kernel,diagonal_both,diagonal_both,diagonal_both]
    exact G.nullity hp
  mass := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← both_left,diagonal_both]
    exact G.mass hp
  contract := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← both_right,diagonal_both,diagonal_both]
    exact G.contract hp
  rich := by
    rintro _ ⟨K,hk,rfl⟩
    obtain ⟨v,hv,hr⟩ := G.rich hk
    refine ⟨fun i => (v i,v i),fun i => ⟨hv i,hv i⟩,?_⟩
    rintro J _ f hf _ ⟨P,hp,rfl⟩ hx u hu
    have hall := hr f hf hp hx.1
    exact ⟨hall (fun j => (hu j).1),hall (fun j => (hu j).2)⟩

#print axioms both_probe
#print axioms unary_infs
#print axioms geometry

end Graviterra.Hat.Double

end
end HatDoubleGeometry

section HatDoubleModel

/-!
# Graviterra — lifting one model to two copies of a second interpretation

The coset condition separates over components. Every named linear equation
therefore has a doubled interpretation in the same language, and the
general lifting theorem applies with two different underlying spaces.
-/

noncomputable section
namespace Graviterra.Hat.Double

open Function Set Cardinal ScalarWitness ScalarFibres ScalarExchange
open scoped Cardinal

variable {V U : Type} [AddCommGroup V] {κ : Cardinal.{0}} {D : Language}

theorem compact_square {sub : U → Set V} (h : CosetCompact sub) :
    CosetCompact (fun L => square (sub L)) := by
  intro A ne F hn hc hd
  choose L hl using hc
  have h₁ (i) (a : V × V) (ha : a ∈ F i) (b : V) :
      b ∈ Prod.fst '' F i ↔ b - a.1 ∈ sub (L i) := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((hl i a ha v).mp hv).1
    intro hb
    exact ⟨(b,a.2),(hl i a ha _).mpr ⟨hb,((hl i a ha a).mp ha).2⟩,rfl⟩
  have h₂ (i) (a : V × V) (ha : a ∈ F i) (b : V) :
      b ∈ Prod.snd '' F i ↔ b - a.2 ∈ sub (L i) := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((hl i a ha v).mp hv).2
    intro hb
    exact ⟨(a.1,b),(hl i a ha _).mpr ⟨((hl i a ha a).mp ha).1,hb⟩,rfl⟩
  have directed (f : V × V → V) (i j : A) :
      ∃ k, f '' F k ⊆ (f '' F i) ∩ (f '' F j) := by
    obtain ⟨k,hk⟩ := hd i j
    refine ⟨k,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,(hk hv).1,rfl⟩,⟨v,(hk hv).2,rfl⟩⟩
  obtain ⟨x,hx⟩ := h (fun i => Prod.fst '' F i) (fun i => (hn i).image _)
    (fun i => ⟨L i,by rintro _ ⟨v,hv,rfl⟩; exact h₁ i v hv⟩) (directed _)
  obtain ⟨y,hy⟩ := h (fun i => Prod.snd '' F i) (fun i => (hn i).image _)
    (fun i => ⟨L i,by rintro _ ⟨v,hv,rfl⟩; exact h₂ i v hv⟩) (directed _)
  refine ⟨(x,y),?_⟩
  intro i
  obtain ⟨v,hv⟩ := hn i
  exact (hl i v hv _).mpr ⟨(h₁ i v hv x).mp (hx i),(h₂ i v hv y).mp (hy i)⟩

def model (M : Model D V κ) : Model D (V × V) κ where
  G := geometry M.G
  sub L := square (M.sub L)
  ev P := both (M.ev P)
  ordered L K := (M.ordered L K).trans (square_mono _ _).symm
  meets A v := by
    change v.1 ∈ M.sub (D.infs A) ∧ v.2 ∈ M.sub (D.infs A) ↔ _
    rw [M.meets,M.meets]
    exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩
  unary L := ⟨_,M.unary L,rfl⟩
  label P := ⟨_,M.label P,rfl⟩
  zero P := ⟨M.zero P,M.zero P⟩
  add P _ _ hx hy := ⟨M.add P hx.1 hy.1,M.add P hx.2 hy.2⟩
  diff P _ _ hx hy := ⟨M.diff P hx.1 hy.1,M.diff P hx.2 hy.2⟩
  direction P := (congrArg square (M.direction P)).trans (both_vert _)
  full := by intro I _; rw [M.full,both_full]
  both P Q := (congrArg both (M.both P Q)).trans (both_inter _ _)
  pull f P u := and_congr (M.pull f P (Prod.fst ∘ u)) (M.pull f P (Prod.snd ∘ u))
  drop P u := by
    change Prod.fst ∘ u ∈ M.ev (D.drop P) ∧ Prod.snd ∘ u ∈ M.ev (D.drop P) ↔ _
    rw [M.drop,M.drop]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      refine ⟨(x,y),?_⟩
      change Prod.fst ∘ plug u (x,y) ∈ M.ev P ∧ Prod.snd ∘ plug u (x,y) ∈ M.ev P
      rw [plug_apply,plug_apply]
      exact ⟨hx,hy⟩
    rintro ⟨v,hv⟩
    change Prod.fst ∘ plug u v ∈ M.ev P ∧ Prod.snd ∘ plug u v ∈ M.ev P at hv
    rw [plug_apply,plug_apply] at hv
    exact ⟨⟨_,hv.1⟩,⟨_,hv.2⟩⟩
  compact := compact_square M.compact

variable {K : Type} [Field K] [Module K V] {M N : Model D V κ}

theorem linear (L : ScalarLift.LinearLanguage M N K) :
    ScalarLift.LinearLanguage M (model N) K where
  scalar k := by
    obtain ⟨P,hp,hq⟩ := L.scalar k
    refine ⟨P,hp,?_⟩
    intro u
    rw [Prod.ext_iff]
    exact and_congr (hq (Prod.fst ∘ u)) (hq (Prod.snd ∘ u))
  sum := by
    obtain ⟨P,hp,hq⟩ := L.sum
    refine ⟨P,hp,?_⟩
    intro u
    rw [Prod.ext_iff]
    exact and_congr (hq (Prod.fst ∘ u)) (hq (Prod.snd ∘ u))

theorem lift (L : ScalarLift.LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (size : #(V ⊕ (V × V)) ≤ κ) :
    ∃ g : V ≃ₗ[K] V × V, ∀ {I : Type} [Fintype I] (P : D.Pred I) (u : I → V),
      u ∈ M.ev P ↔ onBoth (N.ev P) (g ∘ u) := by
  obtain ⟨g,hg,_⟩ := ScalarLift.lift _ _ K (linear L) hκ size
    (fun _ : Empty => id) (fun _ => id) (fun i => i.elim)
  exact ⟨g,hg⟩

#print axioms compact_square
#print axioms model
#print axioms linear
#print axioms lift

end Graviterra.Hat.Double

end
end HatDoubleModel

section HatDouble

/-!
# Graviterra — one simultaneous self-doubling of the arithmetic model

A single rational linear equivalence with the square tests every finite
arithmetic predicate componentwise. This includes all the graphs in the
arithmetic table in all arities at once.
-/

noncomputable section
namespace Graviterra.Hat

open Function Set Cardinal ScalarTerms
open scoped Cardinal

theorem double_ambient {V K : Type} [AddCommGroup V] [Field K] [Module K V]
    {κ : Cardinal.{0}} {W : ScalarMeets.Space V κ} (H : Ambient W)
    (hK : WithLinear H.alg K) (hκ : ℵ₀ < κ) (size : #(V ⊕ (V × V)) ≤ κ) :
    ∃ g : V ≃ₗ[K] V × V, ∀ {I : Type} [Fintype I] {P : Set (I → V)},
      H.alg.has P → ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v) := by
  let F := fun _ : Bool => (id : V → V)
  have h : Facts H H.alg F := by
    refine ⟨?_,?_,?_⟩
    · intro I _ P hp
      exact hp
    · intro b
      exact H.alg.diag
    intro n P _
    rfl
  let D := paired h
  obtain ⟨g,hg⟩ := Double.lift (ScalarPairs.linear D K (lin K h hK)) hκ size
  refine ⟨g,?_⟩
  intro I _ P hp
  let p : ScalarPairs.Pred D I := ⟨fun _ => P,fun [_] => old H.alg F hp⟩
  exact hg p

variable (S : System) [Module ℚ (Space S)]

theorem double :
    ∃ g : Space S ≃ₗ[ℚ] Space S × Space S,
      ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
        ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v) := by
  apply double_ambient (ambient S) (linear S) aleph0_lt_continuum
  simp [mk_sum,mk_prod,card_space]

/-- The chosen isomorphism works for every named graph simultaneously. -/
theorem double_graphs :
    ∃ g : Space S ≃ₗ[ℚ] Space S × Space S,
      (∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
        ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v)) ∧
      ∀ T : Space S → Space S, (ambient S).alg.has (graph T) →
        ∀ x, g (T x) = ScalarExchange.double T (g x) := by
  obtain ⟨g,hg⟩ := double S
  refine ⟨g,hg,?_⟩
  intro T hT x
  have h := (hg hT (ScalarLift.pair x (T x))).mp rfl
  change T (g x).1 = (g (T x)).1 ∧ T (g x).2 = (g (T x)).2 at h
  exact Prod.ext h.1.symm h.2.symm

#print axioms double_ambient
#print axioms double
#print axioms double_graphs

end Graviterra.Hat

end
end HatDouble

section ScalarInvolution

/-!
# Graviterra — the exchange is an involution on the original vectors

Transport the doubled interchange through a single self-doubling of the
entire arithmetic space. The resulting involution commutes with the frame
selectors and must move the arithmetic table.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarGenerated

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S}

structure Interchange (D : Old (Space S)) (X Y : Space S →+ Space S)
    (J : Space S ≃ₗ[ℚ] Space S) : Prop where
  twice : Involutive J
  forward : ∀ x, J (X x) = Y (J x)
  backward : ∀ x, J (Y x) = X (J x)
  fixed : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P →
    ∀ v, v ∈ P ↔ J ∘ v ∈ P

theorem actual (inc : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (sw : Swap ℚ D X Y) :
    ∃ J, Interchange D X Y J := by
  obtain ⟨g,hg,ge⟩ := double_graphs S
  obtain ⟨j,hj,hxj,hyj,hs⟩ := sw
  let J := g.trans (j.trans g.symm)
  have e (x) : g (J x) = j (g x) := g.apply_symm_apply _
  refine ⟨J,?_,?_,?_,?_⟩
  · intro x
    apply g.injective
    rw [e,e,hj]
  · intro x
    apply g.injective
    rw [e,ge _ hx,hxj,ge _ hy,e]
  · intro x
    apply g.injective
    rw [e,ge _ hy,hyj,ge _ hx,e]
  intro I _ P hP v
  have a : g ∘ (J ∘ v) = j ∘ (g ∘ v) := funext fun _ => e _
  rw [hg (inc hP) v,hg (inc hP) (J ∘ v),a,hs hP]

theorem Interchange.commutes {J : Space S ≃ₗ[ℚ] Space S}
    (h : Interchange D X Y J) {T : Space S → Space S}
    (ht : D.has (ScalarTerms.graph T)) (x : Space S) : J (T x) = T (J x) := by
  have w := (h.fixed ht (ScalarLift.pair x (T x))).mp rfl
  exact Eq.symm w

theorem Interchange.setwise {J : Space S ≃ₗ[ℚ] Space S}
    (h : Interchange D X Y J) {K : Type} [Fintype K] {P : Set (K → Space S)}
    (hp : D.has P) : (fun v => J ∘ v) '' P = P := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact (h.fixed hp v).mp hv
  intro v hv
  exact ⟨J ∘ v,(h.fixed hp v).mp hv,funext fun _ => h.twice _⟩

end

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {A : Type} [Countable A] (cuts : A → Cuts I)

structure Witness (c : Dyadic.Field2) (J : V I u hu ≃ₗ[ℚ] V I u hu)
    : Prop extends Interchange (diagram u hu cuts) (shear I u hu) (action I u hu c) J where
  frames : ∀ e : Selector I, ∀ x, J (frame u hu e x) = frame u hu e (J x)
  moved : ¬ ∀ T ∈ arithmeticOperators I u hu, J ∘ T ∘ J.symm ∈ arithmeticOperators I u hu

theorem witnesses :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ J, Witness u hu cuts c J := by
  obtain ⟨bad,hb,h⟩ := countable_exchange u hu cuts
  refine ⟨bad,hb,?_⟩
  intro c hc
  obtain ⟨J,hJ⟩ := actual (incl (data u hu cuts)) (has_graph _ (stageShear I u hu))
    (Dyadic.arithmetic (dyadic I u hu) c) (h c hc).2
  exact ⟨J,hJ,fun e => hJ.commutes (has_frame u hu cuts e),
    obstruction I u hu c J.toEquiv hJ.forward⟩

theorem witness : ∃ c J, Witness u hu cuts c J := by
  obtain ⟨bad,hb,h⟩ := witnesses u hu cuts
  obtain ⟨c,hc⟩ := Dyadic.outside hb
  exact ⟨c,h c hc⟩

#print axioms actual
#print axioms Interchange.commutes
#print axioms Interchange.setwise
#print axioms witnesses
#print axioms witness

end Graviterra.Gaussian
end

end ScalarInvolution

section ShearVariance

/-!
# Graviterra — exact second moment for perturbing a weighted observation

Use scores before division by √m. At m=2N⁴ a threshold tN² amounts to
threshold t/√2 in standard units. Arbitrary real thresholds are retained,
and this parametrization gives a particularly simple variance identity.
-/

noncomputable section
namespace Graviterra.Shear
open Finset

abbrev Params (K : Type) := K × K × K × K
abbrev Test := Params ℝ

def rational (x : Params ℚ) : Test :=
  ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2 : ℝ))

namespace Test
variable {m : ℕ}

def score (p : Test) := weighted p.1 p.2.1 p.2.2.1

def threshold (p : Test) (N : ℕ) : ℝ := (N:ℝ)^2 * p.2.2.2

def margin (p : Test) (N : ℕ) (w : Word m) : ℝ :=
  p.score.value w - p.threshold N

def variance (p : Test) : ℝ := p.1^2 + p.2.1^2 + p.2.2.1^2

def error (p : Test) : ℝ := 2 * p.variance + p.2.2.2^2

lemma signed_sub (a b : ℝ) (x : Bool) :
    signed (a-b) x = signed a x - signed b x := by
  cases x <;> simp [signed]
  ring

lemma triple_sub (a b c d e f : ℝ) (x : Site) :
    triple (a-b) (c-d) (e-f) x = triple a c e x - triple b d f x := by
  simp only [triple, signed_sub]
  ring

lemma margin_sub (p q : Test) (N : ℕ) (w : Word m) :
    (p - q).margin N w = p.margin N w - q.margin N w := by
  simp only [margin, threshold, score, weighted_sum, Prod.fst_sub, Prod.snd_sub,
    triple_sub, Finset.sum_sub_distrib]
  ring

lemma site_energy (C Y t a b c : ℝ) :
    (∑ i : Site, C * (Y + (t - triple a b c i)^2)) =
      8 * C * (Y + (a^2 + b^2 + c^2) + t^2) := by
  simp only [Site, Fintype.sum_prod_type, Fintype.sum_bool, triple, signed,
    Bool.false_eq_true, ite_false, ite_true]
  ring

theorem energy (p : Test) (m : ℕ) (t : ℝ) :
    (∑ w : Word m, (p.score.value w - t)^2) =
      (8:ℝ)^m * (m * p.variance + t^2) := by
  induction m generalizing t with
  | zero =>
    simp [Word, Score.value]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Site)), Fintype.sum_prod_type]
    have h (i : Site) (w : Word m) :
        p.score.value (Fin.cons i w : Word (m+1)) - t =
          p.score.value w - (t - triple p.1 p.2.1 p.2.2.1 i) := by
      simp [score, weighted_sum, Fin.sum_univ_succ]
      ring
    change (∑ i : Site, ∑ w : Word m, (p.score.value (Fin.cons i w : Word (m+1)) - t)^2) = _
    simp only [h, ih]
    rw [site_energy]
    unfold variance
    push_cast
    ring

/-- Exact sum of squared perturbations, including a varying threshold. -/
theorem difference_energy (p q : Test) (N : ℕ) :
    (∑ w : Word (2*N^4), (p.margin N w - q.margin N w)^2) =
      (8:ℝ)^(2*N^4) * (N:ℝ)^4 * (p-q).error := by
  simp only [← margin_sub]
  unfold margin
  rw [energy]
  unfold threshold error
  push_cast
  ring

end Test

#print axioms Test.margin_sub
#print axioms Test.energy
#print axioms Test.difference_energy

end Graviterra.Shear
end

end ShearVariance

section ShearDifference

/-!
# Graviterra — quantitative continuity of finite score cuts

Only words near the original threshold or with a large squared perturbation
can change their status. The argument uses exact finite counting rather than
a limiting Gaussian distribution or pointwise convergence of the thresholds.
-/

noncomputable section
namespace Graviterra.Shear.Test
open Finset

abbrev Bad (p q : Test) (N : ℕ) :=
  {w : Word (2*N^4) // ¬(0 ≤ p.margin N w ↔ 0 ≤ q.margin N w)}

def displacement (p q : Test) (N : ℕ) : ℝ :=
  Nat.card (p.Bad q N) / (8:ℝ)^(2*N^4)

private lemma indicator_sum {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] (c : ℝ) :
    (∑ x : α, if P x then c else 0) = (Nat.card {x // P x} : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

private lemma indicator_le (a b t δ v : ℝ) (h : 0 ≤ δ) (hv : δ ≤ v) :
    (if ¬ (0 ≤ a - t ↔ 0 ≤ b) then δ^2 else 0) ≤
      (if t - v ≤ a ∧ a < t - v + 3*v then δ^2 else 0) + (a - t - b)^2 := by
  split
  · rename_i e
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    rename_i out
    rw [zero_add]
    have d : δ ≤ |a - t - b| := by
      by_cases h0 : 0 ≤ a - t
      · have hb : b < 0 := lt_of_not_ge fun q => e ⟨fun _ => q, fun _ => h0⟩
        have hm : t - v ≤ a := by linarith
        have hg := le_of_not_gt fun u => out ⟨hm,u⟩
        exact le_trans (by linarith) (le_abs_self _)
      have hb : 0 ≤ b := by
        by_contra hn
        exact e ⟨fun x => (h0 x).elim,fun x => (hn x).elim⟩
      have hc : a < t - v + 3*v := by linarith
      have hl : a < t - v := lt_of_not_ge fun u => out ⟨u,hc⟩
      exact le_trans (by linarith) (neg_le_abs _)
    simpa using pow_le_pow_left₀ h d 2
  split <;> positivity

/-- Total cost of bad words in units of the squared strip half-width. -/
theorem displacement_total (p q : Test) (N k : ℕ) {δ : ℝ}
    (h : 0 ≤ δ) (hv : δ ≤ k * p.score.gap) :
    (Nat.card (p.Bad q N) : ℝ) * δ^2 ≤
      (Nat.card (p.score.Band (2*N^4) k (p.threshold N - k*p.score.gap)) : ℝ) * δ^2 +
        (8:ℝ)^(2*N^4) * (N:ℝ)^4 * (p-q).error := by
  have hp (w : Word (2*N^4)) :
      (if ¬ (0 ≤ p.margin N w ↔ 0 ≤ q.margin N w) then δ^2 else 0) ≤
      (if p.threshold N - k*p.score.gap ≤ p.score.value w ∧ p.score.value w <
          p.threshold N - k*p.score.gap + (3*k : ℕ) * p.score.gap then δ^2 else 0) +
        (p.margin N w - q.margin N w)^2 := by
    have h' := indicator_le (p.score.value w) (q.margin N w) (p.threshold N)
      _ _ h hv
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc (3 : ℝ)]
    exact h'
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hp w)
  rw [Finset.sum_add_distrib, indicator_sum, indicator_sum, difference_energy] at hs
  exact hs

theorem displacement_bound (p q : Test) {N k : ℕ} (hN : 0 < N) (hk : 0 < k) {r : ℝ}
    (hr : 0 < r) (hv : r * (N:ℝ)^2 ≤ k * p.score.gap) :
    p.displacement q N ≤ 3 * k / (N:ℝ)^2 + (p-q).error / r^2 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let t := p.threshold N - k * p.score.gap
  have hcast :
      (Nat.card (p.score.Band (2*N^4) k t) : ℝ) * (N:ℝ)^2 ≤
        (8:ℝ)^(2*N^4) * (3 * k) := by
    have hi : Nat.card (p.score.Band (2*N^4) k t) * N^2 ≤ 8^(2*N^4) * (3*k) := by
      calc
        _ ≤ (4^(2*N^4) * (3*k * (N^4).centralBinom)) * N^2 :=
          Nat.mul_le_mul_right _ (p.score.band_card (N^4) hk t)
        _ = 4^(2*N^4) * (N^2 * (N^4).centralBinom) * (3*k) := by ring
        _ ≤ 4^(2*N^4) * 2^(2*N^4) * (3*k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (central_scale N))
        _ = _ := by rw [← mul_pow]; norm_num
    exact_mod_cast hi
  have hb := p.displacement_total q N k (by positivity) hv
  have hmul := mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ r^2 * (N:ℝ)^2)
  unfold displacement
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^2 by positivity)
  unfold t at hmul
  linarith only [hb, hmul]

#print axioms displacement_total
#print axioms displacement_bound

end Graviterra.Shear.Test
end

end ShearDifference

section ShearRational

/-!
# Graviterra — one rational test approximates a real score cut at all large depths

For d positive the disagreement occupies at most 13/d of the word coordinates,
simultaneously at every depth N ≥ d. The approximation may depend on the weights
and threshold but is independent of the depth and of the free ultrafilter.
-/

noncomputable section
namespace Graviterra.Shear.Test

lemma rational_square (x : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∃ q : ℚ, (x-q)^2 ≤ δ^2 := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x-δ < x by linarith)
  exact ⟨q,pow_le_pow_left₀ (by linarith) (by linarith) 2⟩

lemma rational_error (p : Test) {δ : ℝ} (h : 0 < δ) :
    ∃ q : Params ℚ, (p - rational q).error ≤ 7 * δ^2 := by
  obtain ⟨a,ha⟩ := rational_square p.1 h
  obtain ⟨b,hb⟩ := rational_square p.2.1 h
  obtain ⟨c,hc⟩ := rational_square p.2.2.1 h
  obtain ⟨t,ht⟩ := rational_square p.2.2.2 h
  refine ⟨(a,b,c,t),?_⟩
  simp only [rational,error,variance,Prod.fst_sub,Prod.snd_sub]
  linarith only [ha,hb,hc,ht]

lemma constant_value (p : Test) (h : p.score.gap = 0) {m : ℕ} (w : Word m) :
    p.score.value w = 0 := by
  have he (x y : Site) : p.score.site x = p.score.site y := by
    apply le_antisymm
    · simpa only [h, mul_zero, add_zero] using p.score.site_le x y
    · simpa only [h, mul_zero, add_zero] using p.score.site_le y x
  have hd := he (true,true,true) (false,false,false)
  simp [score, triple, signed] at hd
  apply Finset.sum_eq_zero
  intro i _
  rw [he _ (true,true,true)]
  simp [score, triple, signed]
  linarith

lemma constant_exact (p : Test) (h : p.score.gap = 0) :
    ∃ q : Params ℚ, ∀ N : ℕ, 0 < N → p.displacement (rational q) N = 0 := by
  let q : Params ℚ := (0,0,0,if p.2.2.2 ≤ 0 then 0 else 1)
  have hq {m : ℕ} (w : Word m) : (rational q).score.value w = 0 := by
    simp [score, weighted_sum, triple, signed, rational, q]
  refine ⟨q,fun N hN => ?_⟩
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hm (w : Word (2*N^4)) : 0 ≤ p.margin N w ↔ 0 ≤ (rational q).margin N w := by
    rw [margin, margin, p.constant_value h, hq, sub_nonneg, sub_nonneg]
    unfold threshold
    by_cases ht : p.2.2.2 ≤ 0
    · simp [q, rational, ht, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (N:ℝ)) ht]
    have ht' := mul_pos (sq_pos_of_pos hn) (lt_of_not_ge ht)
    simp [q, rational, ht, not_le.mpr ht', not_le.mpr (sq_pos_of_pos hn)]
  have : IsEmpty (p.Bad (rational q) N) := ⟨fun w => w.property (hm w.val)⟩
  rw [displacement, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

private lemma choose_width {N d : ℕ} (hd : 0 < d) (hN : d ≤ N) :
    ∃ k : ℕ, 0 < k ∧ N^2 ≤ k*d ∧ k*d ≤ 2*N^2 := by
  refine ⟨N^2/d+1, Nat.succ_pos _, ?_, ?_⟩
  · exact ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
  rw [add_mul, one_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (hN.trans (Nat.le_self_pow (by decide) _))

lemma control (p q : Test) {N d : ℕ} (hpos : 0 < p.score.gap) (hd : 0 < d) (hN : d ≤ N) :
    p.displacement q N ≤ 6 / d + (p-q).error / (p.score.gap / (d:ℝ))^2 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let r := p.score.gap / d
  have hr : 0 < r := div_pos hpos hd'
  have hn : (0:ℝ) < N := hd'.trans_le (Nat.cast_le.mpr hN)
  obtain ⟨k,hk,hl,hu⟩ := choose_width hd hN
  have hl' : (N:ℝ)^2 ≤ k * (d:ℝ) := by exact_mod_cast hl
  have hu' : (k:ℝ)*d ≤ 2*(N:ℝ)^2 := by exact_mod_cast hu
  have hv : r * (N:ℝ)^2 ≤ k * p.score.gap := by
    unfold r
    field_simp
    linarith only [hl']
  have h₁ : 3 * (k:ℝ) / (N:ℝ)^2 ≤ 6 / d := by
    field_simp
    linarith only [hu']
  exact (p.displacement_bound q (hd.trans_le hN) hk hr hv).trans (add_le_add h₁ (le_refl _))

/-- Simultaneous rational approximation of a single test. -/
theorem rational_test (p : Test) {d : ℕ} (hd : 0 < d) :
    ∃ q : Params ℚ, ∀ N : ℕ, d ≤ N → p.displacement (rational q) N ≤ 13 / d := by
  rcases p.score.nonneg.eq_or_lt with h0 | hpos
  · obtain ⟨q,hq⟩ := p.constant_exact h0.symm
    refine ⟨q, fun N hN => ?_⟩
    rw [hq N (hd.trans_le hN)]
    positivity
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let r := p.score.gap / d
  have hr : 0 < r := div_pos hpos hd'
  obtain ⟨q,hq⟩ := p.rational_error (div_pos hr hd')
  refine ⟨q,fun N hN => ?_⟩
  have h₂ : (p - rational q).error / r^2 ≤ 7 / (d:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < r^2)).mpr
    refine hq.trans ?_
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    field_simp
    linarith only [hd1]
  refine (p.control (rational q) hpos hd hN).trans ?_
  refine (add_le_add (le_refl _) h₂).trans_eq ?_
  rw [← add_div]
  norm_num

#print axioms constant_exact
#print axioms rational_test

end Graviterra.Shear.Test
end

end ShearRational

section ShearCompare

/-!
# Graviterra — a record bound on the dimension of disagreement

A record on a stage subgroup determines the image modulo another subgroup
whenever equal records imply that the difference lies in the other subgroup.
The bound passes to normalized dimensions along any cofinal ultrafilter.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

theorem size_spread_record {A B : Type} (E : Type) [Finite E] [Nontrivial E]
    [AddCommGroup A] [Finite A] [Finite B] (P Q : AddSubgroup A) (record : A → B)
    (det : ∀ x y, x ∈ P → y ∈ P → record x = record y → x-y ∈ Q) :
    size E P - size E ↥(P ⊓ Q) ≤ size E B := by
  rw [← size_cosets]
  let f : (cosets P Q).range → B := fun b => record (b.property.choose : A)
  have hf : Function.Injective f := by
    intro x y he
    refine Subtype.ext (x.property.choose_spec.symm.trans (Eq.trans ?_ y.property.choose_spec))
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      (det _ _ x.property.choose.property y.property.choose.property he)
  exact size_le _ (Nat.card_le_card_of_injective _ hf)

theorem dim_spread {S : System} {J : Type} [Fintype J]
    (P Q : Label S J) {r : ℝ}
    (h : ∀ᶠ n in atTop, spread P Q n ≤ r) :
    dim P - dim (P ⊓ Q) ≤ r :=
  le_of_tendsto ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q))) (h.filter_mono S.cofinal)

#print axioms size_spread_record
#print axioms dim_spread

end Graviterra.Shear
end

end ShearCompare

section ShearDense

/-!
# Graviterra — separating the real score cuts by countably many rational tests

For fixed frame coordinates (which can vary with depth), one rational choice
per frame simultaneously approximates the real weights and threshold in the
dimension metric. The bound works along every cofinal ultrafilter.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

lemma Test.displacement_comm (p q : Test) (N : ℕ) :
    p.displacement q N = q.displacement p N := by
  have e : p.Bad q N ≃ q.Bad p N :=
    { toFun := fun x => ⟨x.val,fun h => x.property h.symm⟩
      invFun := fun x => ⟨x.val,fun h => x.property h.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Test.displacement, Test.displacement, Nat.card_congr e]

abbrev Frames (I : Type) := (n : ℕ) → I → Frame (depth n)
abbrev Tests (I : Type) := ℕ → I → Test

variable {I : Type} (B : Frames I) (p q : Tests I)

def tested : Cuts I := fun n i =>
  ⟨B n i,(p n i).score,(p n i).threshold (depth n)⟩

abbrev Changes (J : Type) (n : ℕ) :=
  J → (i : I) → (p n i).Bad (q n i) (depth n) → R (depth n)

def changes (J : Type) (n : ℕ) (x : J → Alphabet I n) : Changes p q J n :=
  fun j i w => (B n i).coords (slots n) (x j i) w.val

theorem changes_sub (J : Type) (n : ℕ) (x y : J → Alphabet I n)
    (hx : x ∈ inputs (tested B p) J n) (hy : y ∈ inputs (tested B p) J n)
    (e : changes B p q J n x = changes B p q J n y) :
    x-y ∈ inputs (tested B q) J n := by
  intro j i w hw
  change (B n i).coords (slots n) (x j i - y j i) w = 0
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  by_cases h : (p n i).score.value w < (p n i).threshold (depth n)
  · exact (hx j i w h).trans (hy j i w h).symm
  refine congrFun (congrFun (congrFun e j) i) ⟨w,fun eq => ?_⟩
  exact (not_le.mpr hw) (sub_nonneg.mp (eq.mp (sub_nonneg.mpr (le_of_not_gt h))))

variable (J : Type) [Fintype J] [Fintype I] [Nonempty I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

def testLabel := frameCut (tested B p) J u hu

theorem spread_le_changes (n : ℕ) {r : ℝ}
    (h : ∀ i, (p n i).displacement (q n i) (depth n) ≤ r) :
    spread (testLabel B p J u hu) (testLabel B q J u hu) n ≤ Fintype.card J * r := by
  refine (size_spread_record (Alphabet I n) _ _ (changes B p q J n)
    (changes_sub B p q J n)).trans ?_
  exact size_records (E := Core n) (J := J) (card_stage (depth n) (slots n))
    (Nat.succ_pos _) (fun i => (p n i).Bad (q n i) (depth n)) h

/-- The dimension metric used by the scalar exchange theorem, on hats. -/
def separation {S : System} {K : Type} (P Q : Label S K) : ℝ :=
  dim P + dim Q - 2 * dim (P ⊓ Q)

theorem test_separation {r : ℝ}
    (h : ∀ᶠ n in along (gaussian I u hu),
      ∀ i, (p n i).displacement (q n i) (depth n) ≤ r) :
    separation (testLabel B p J u hu) (testLabel B q J u hu) ≤
      2 * Fintype.card J * r := by
  let P := testLabel B p J u hu
  let Q := testLabel B q J u hu
  have h₁ : dim P - dim (P ⊓ Q) ≤ Fintype.card J * r :=
    le_of_tendsto ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q)))
      (h.mono fun n hn => spread_le_changes B p q J u hu n hn)
  have h₂ : dim Q - dim (Q ⊓ P) ≤ Fintype.card J * r :=
    le_of_tendsto ((dim_tendsto Q).sub (dim_tendsto (Q ⊓ P)))
      (h.mono fun n hn => spread_le_changes B q p J u hu n
        (fun i => (Test.displacement_comm ..).trans_le (hn i)))
  rw [inf_comm] at h₂
  change dim P + dim Q - 2 * dim (P ⊓ Q) ≤ _
  linarith only [h₁,h₂]

def weightedLabel (a : I → Test) := testLabel B (fun _ => a) J u hu

def rationalLabel (b : I → Params ℚ) := weightedLabel B J u hu (rational ∘ b)

/-- The same rational perturbation works at every arity and every ultrafilter. -/
theorem rational_approx (a : I → Test) {d : ℕ} (hd : 0 < d) :
    ∃ b : I → Params ℚ, ∀ (J : Type) [Fintype J] (u : Ultrafilter ℕ)
      (hu : (u : Filter ℕ) ≤ atTop),
      separation (weightedLabel B J u hu a) (rationalLabel B J u hu b) ≤
        26 * Fintype.card J / d := by
  choose b hb using fun i => (a i).rational_test hd
  refine ⟨b,fun K _ v hv => ?_⟩
  have h := test_separation B (fun _ => a) (fun _ => rational ∘ b) K v hv (r := 13/d)
    (((eventually_ge_atTop d).filter_mono hv).mono
      (fun n hn i => hb i (depth n) (hn.trans (Nat.le_succ n))))
  refine h.trans_eq ?_
  ring

theorem rational_dense (a : I → Test) {ε : ℝ} (he : 0 < ε) :
    ∃ b : I → Params ℚ,
      separation (weightedLabel B J u hu a) (rationalLabel B J u hu b) < ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (26 * (Fintype.card J : ℝ) / ε)
  have h : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  obtain ⟨b,hb⟩ := rational_approx B a (Nat.cast_pos.mp h)
  refine ⟨b,(hb J u hu).trans_lt ((div_lt_iff₀ h).mpr ?_)⟩
  rwa [mul_comm ε, ← div_lt_iff₀ he]

#print axioms changes_sub
#print axioms test_separation
#print axioms rational_approx
#print axioms rational_dense

end Graviterra.Shear
end

end ShearDense

section ShearSphere

/-!
# Graviterra — compactifying depth-dependent score tests

Positive rescaling leaves the accepted words unchanged. Replace the zero test by
a strictly negative threshold before taking unit representatives. Their limit
along any ultrafilter is still a nonzero test. The word count estimates then
control the cost of passing to this fixed limiting test.
-/

noncomputable section
namespace Graviterra.Shear.Test
open Filter Topology

lemma signed_smul (r a : ℝ) (x : Bool) :
    signed (r*a) x = r * signed a x := by
  cases x <;> simp [signed]

lemma margin_smul (p : Test) (r : ℝ) (N : ℕ) {m : ℕ} (w : Word m) :
    (r • p).margin N w = r * p.margin N w := by
  simp only [margin, score, weighted_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    triple, signed_smul, threshold, mul_sub, Finset.mul_sum, mul_add]
  ring

def unitTest (p : Test) : Test :=
  if p = 0 then (0,0,0,-1) else ‖p‖⁻¹ • p

lemma unitTest_norm (p : Test) : ‖p.unitTest‖ = 1 := by
  unfold unitTest
  split
  · simp [Prod.norm_def]
  rename_i h
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma unitTest_iff (p : Test) (N : ℕ) {m : ℕ} (w : Word m) :
    0 ≤ p.unitTest.margin N w ↔ 0 ≤ p.margin N w := by
  unfold unitTest
  split
  · rename_i h
    subst p
    simp [margin, score, weighted_sum, threshold, triple, signed]
  rename_i h
  rw [margin_smul, mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr h))]

theorem unit_limit (u : Ultrafilter ℕ) (p : ℕ → Test) :
    ∃ a : Test, a ≠ 0 ∧ Tendsto (fun n => (p n).unitTest) u (𝓝 a) := by
  obtain ⟨a,ha,ht⟩ := (isCompact_sphere (0 : Test) 1).ultrafilter_le_nhds'
    (u.map (fun n => (p n).unitTest))
    (show ∀ᶠ n in (u : Filter ℕ), (p n).unitTest ∈ Metric.sphere (0 : Test) 1 from
      Eventually.of_forall (fun n => mem_sphere_zero_iff_norm.mpr (unitTest_norm _)))
  refine ⟨a,?_,ht⟩
  exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp ha).trans_ne one_ne_zero)

theorem tendsto_error {l : Filter ℕ} {p : ℕ → Test} {a : Test}
    (h : Tendsto p l (𝓝 a)) :
    Tendsto (fun n => (a - p n).error) l (𝓝 0) := by
  have ht : Tendsto (fun n => a - p n) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).sub h
  have hh := (((ht.fst_nhds.pow 2).add (ht.snd_nhds.fst_nhds.pow 2)).add
    (ht.snd_nhds.snd_nhds.fst_nhds.pow 2)).const_mul 2
  simpa [error, variance] using hh.add (ht.snd_nhds.snd_nhds.snd_nhds.pow 2)

#print axioms unit_limit
#print axioms tendsto_error

end Graviterra.Shear.Test
end

end ShearSphere

section ShearContinuity

/-!
# Graviterra — a fixed test represents any sequence of real weights and thresholds

After positive rescaling, the sequence has a nonzero ultralimit. At a nonzero
limiting score, control disagreement by a strip and a second moment. At a pure
threshold, the same second moment suffices by itself.
-/

noncomputable section
namespace Graviterra.Shear.Test
open Filter Topology

lemma threshold_ne_zero (p : Test) (hp : p ≠ 0) (h : p.score.gap = 0) :
    p.2.2.2 ≠ 0 := by
  have he := p.energy 1 0
  simp [p.constant_value h, variance] at he
  intro ht
  apply hp
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ht))
  all_goals
    change _ = (0:ℝ)
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.1]

theorem constant_control (p q : Test) (hp : p ≠ 0) (h : p.score.gap = 0)
    {N : ℕ} (hN : 0 < N) : p.displacement q N ≤ (p-q).error / (p.2.2.2)^2 := by
  classical
  have ht := p.threshold_ne_zero hp h
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let P (w : Word (2*N^4)) := ¬ (0 ≤ p.margin N w ↔ 0 ≤ q.margin N w)
  have hw (w : Word (2*N^4)) :
      (if P w then (N:ℝ)^4 * (p.2.2.2)^2 else 0) ≤
        (p.margin N w - q.margin N w)^2 := by
    split
    · rename_i e
      have he : (N:ℝ)^4 * (p.2.2.2)^2 = (p.margin N w)^2 := by
        rw [margin, p.constant_value h, threshold]
        ring
      rw [he]
      by_cases ha : 0 ≤ p.margin N w
      · have hb : q.margin N w < 0 := lt_of_not_ge fun hb => e ⟨fun _ => hb,fun _ => ha⟩
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb.le]
      have hb : 0 ≤ q.margin N w := by
        by_contra hh
        exact e ⟨fun x => (ha x).elim,fun x => (hh x).elim⟩
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hb]
    exact sq_nonneg _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hw w)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, difference_energy] at hs
  change (Nat.card (p.Bad q N) : ℝ) * _ ≤ _ at hs
  unfold displacement
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero ht)]
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^4 by positivity)
  linarith only [hs]

theorem eventually_cost {l : Filter ℕ} (hl : l ≤ atTop) {a : Test} (ha : a ≠ 0)
    {p : ℕ → Test} (h : Tendsto p l (𝓝 a)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, a.displacement (p n) (n+1) ≤ ε := by
  have small (r : ℝ) {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n in l, (a-p n).error / r ≤ δ := by
    have ht := (tendsto_error h).div_const r
    rw [zero_div] at ht
    exact ht.eventually (ge_mem_nhds hd)
  rcases a.score.nonneg.eq_or_lt with h0 | hpos
  · exact (small _ he).mono fun n hn =>
      (a.constant_control (p n) ha h0.symm (Nat.succ_pos n)).trans hn
  obtain ⟨d,hd⟩ := exists_nat_gt (6 / (ε/2))
  have hd' : (0:ℝ) < d := lt_trans (by positivity) hd
  have h₁ : (6:ℝ) / d ≤ ε/2 :=
    ((div_lt_iff₀ hd').mpr (by rwa [mul_comm (ε/2), ← div_lt_iff₀ (half_pos he)])).le
  filter_upwards [(eventually_ge_atTop d).filter_mono hl,
    small ((a.score.gap / (d:ℝ))^2) (half_pos he)] with n hn h₂
  exact (a.control (p n) hpos (Nat.cast_pos.mp hd') (hn.trans (Nat.le_succ _))).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε))

lemma unitTest_displacement (p q : Test) (N : ℕ) :
    p.displacement q.unitTest N = p.displacement q N := by
  unfold displacement Bad
  simp_rw [unitTest_iff]

/-- A depth-dependent test can be frozen with asymptotically negligible loss. -/
theorem freeze (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (p : ℕ → Test) :
    ∃ a : Test, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in (u : Filter ℕ), a.displacement (p n) (n+1) ≤ ε := by
  obtain ⟨a,ha,ht⟩ := unit_limit u p
  refine ⟨a,fun _ he => ?_⟩
  simpa only [unitTest_displacement] using eventually_cost hu ha ht he

#print axioms constant_control
#print axioms eventually_cost
#print axioms freeze

end Graviterra.Shear.Test
end

end ShearContinuity
