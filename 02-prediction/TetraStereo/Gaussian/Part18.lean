module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part07
public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part17

@[expose] public section

section ScalarJointAutomorphism

/-!
# Graviterra — an involution of the least completed joint diagram

There is one change of coordinates on the original space. It exchanges
both operators and every paired limit on that space, inducing a rank
isometry on all arities of the closed diagram with both graphs.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarPairs ScalarTable ScalarExchange Hat Cardinal
open scoped Cardinal
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {F : Bool → Space S → Space S} {g : Space S ≃ₗ[ℚ] Space S}

def translate (g : Space S ≃ₗ[ℚ] Space S) {I : Type} (X : Set (I → Space S)) :=
  (fun v => g ∘ v) '' X

/-- A symmetry is required to act on actual vectors, to keep each old
label, and to be rank-preserving on the enlarged completed diagram. -/
structure Motion (D : Old (Space S)) (F : Bool → Space S → Space S)
    (g : Space S ≃ₗ[ℚ] Space S) : Prop where
  twice : Involutive g
  exchange : ∀ b x, g (F b x) = F (!b) (g x)
  fixed : ∀ {I : Type} [Fintype I] {X : Set (I → Space S)}, D.has X → translate g X = X
  closed : ∀ {I : Type} [Fintype I] {X : Set (I → Space S)}, Full (ambient S) D F X →
    Full (ambient S) D F (translate g X)
  rank : ∀ {I : Type} [Fintype I] {X : Set (I → Space S)}, Full (ambient S) D F X →
    Hat.rank (translate g X) = Hat.rank X

variable (h : Facts (ambient S) D F)

include h

theorem involution (l : WithLinear D ℚ) :
    ∃ g : Space S ≃ₗ[ℚ] Space S, Involutive g ∧ Implements ℚ (ambient S) D F g := by
  obtain ⟨j,hj⟩ := implement (ranks S) h ℚ l aleph0_lt_continuum (space_sum S)
  obtain ⟨a,ha⟩ := Hat.double S
  let g := a.trans ((swapWith j).trans a.symm)
  have e (x) : a (g x) = swapWith j (a x) := a.apply_symm_apply _
  refine ⟨g,?_,?_⟩
  · intro x
    apply a.injective
    rw [e,e,twice]
  intro I _ P hp v
  have eq : a ∘ (g ∘ v) = swapWith j ∘ (a ∘ v) := funext fun _ => e _
  rw [ha (hp.has false),ha (hp.has true),eq]
  exact hj.doubled hp _

theorem motion_of_implements (hi : Involutive g)
    (hg : Implements ℚ (ambient S) D F g) : Motion D F g := by
  refine ⟨hi,?_,?_,?_,?_⟩
  · intro b x
    cases b
    · exact ((hg (basic h (graphs D F).1) (ScalarLift.pair x (F false x))).mp rfl).symm
    exact ((hg (basic h (graphs D F).2) (ScalarLift.pair x (F true x))).mp rfl).symm
  · intro I _ X hx
    exact hg.setwise (basic h (old D F hx)) false
  · intro I _ X hx
    obtain ⟨P,hp,rfl⟩ := (full_iff h).mp hx
    rw [translate,hg.setwise hp false]
    exact hp.full _
  intro I _ X hx
  obtain ⟨P,hp,rfl⟩ := (full_iff h).mp hx
  rw [translate,hg.setwise hp false]
  exact hp.rank (ranks S) h true false

theorem exists_motion (l : WithLinear D ℚ) :
    ∃ g : Space S ≃ₗ[ℚ] Space S, Motion D F g ∧ Implements ℚ (ambient S) D F g := by
  obtain ⟨g,hi,hg⟩ := involution h l
  exact ⟨g,motion_of_implements h hi hg,hg⟩

variable {I : Type} [Fintype I] {X Y : Set (I → Space S)}

theorem Motion.isometry (hg : Motion D F g) (hx : Full (ambient S) D F X)
    (hy : Full (ambient S) D F Y) :
    gap (translate g X) (translate g Y) = gap X Y := by
  have hcap : Full (ambient S) D F (X ∩ Y) :=
    (complete (ranks S) h.old h.graphs).cap hx hy
  have inj : Injective (fun v : I → Space S => g ∘ v) :=
    fun _ _ e => funext fun i => g.injective (congrFun e i)
  have he : translate g X ∩ translate g Y = translate g (X ∩ Y) :=
    (Set.image_inter inj).symm
  unfold gap
  rw [he,hg.rank hx,hg.rank hy,hg.rank hcap]

#print axioms involution
#print axioms motion_of_implements
#print axioms exists_motion
#print axioms Motion.isometry

end Graviterra.ScalarJoint
end

end ScalarJointAutomorphism

section ScalarGenericSwap

/-!
# Graviterra — one-operator rank agreement forces the two-operator swap

For a candidate in the ordinary family, the comparison grid is wholly
old in either frozen coordinate. Thus agreement at one variable, with no
joint tests in the hypothesis, implies the complete joint rank criterion.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {X Y Z : V →+ V} {n : ℕ} {P : Set (Sorts Unit n → V)}

theorem Agrees.frozen (a : Agrees S D X Y) (T : Ranks H) (inc : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (hp : D.has P) (hz : D.has (ScalarTerms.graph Z)) :
    value S P X Z = value S P Y Z ∧ value S P Z X = value S P Z Y := by
  constructor
  · unfold value
    rw [← T.one (H.alg.observe (inc hp) hx (inc hz)),← T.one (H.alg.observe (inc hp) hy (inc hz)),
      first_eq,first_eq]
    exact a (D.cap hp (D.test hz true)) enter (leave false) (fun _ : Unit => .inl ())
  unfold value
  rw [← T.one (H.alg.observe (inc hp) (inc hz) hx),← T.one (H.alg.observe (inc hp) (inc hz) hy),
    second_eq,second_eq]
  exact a (D.cap hp (D.test hz false)) enter (leave true) (fun _ : Unit => .inl ())

variable (M : Setup H D C q U)
include M

theorem Setup.swap_of_agrees (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))
    {c : E} (a : Agrees S D (U 0) (C c)) :
    SameRanks S D (pairOp (U 0) (C c)) := by
  intro n P hp
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hh (j) := a.frozen M.ranks M.old hu (M.ordinary.has c) hp (oldq j)
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  apply ScalarSquare.exchange _ _ (2 * (n : ℝ)) (2 * (n : ℝ))
    (fun i => value S P (C (q i)) (C c)) (fun i => value S P (C c) (C (q i)))
    (fun i j => value S P (C (q i)) (C (q j))) (fun m => (outer M hp c m).1)
    (fun m => (outer M hp c m).2)
  · intro j m
    rw [← (hh j).2]
    exact (outer M hp (q j) m).2
  intro j m
  rw [← (hh j).1]
  exact (outer M hp (q j) m).1

theorem Setup.facts_of_agrees (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))
    {c : E} (a : Agrees S D (U 0) (C c)) :
    Facts H D (pairOp (U 0) (C c)) :=
  facts M (c := c) (M.swap_of_agrees oldq a)

#print axioms Agrees.frozen
#print axioms Setup.swap_of_agrees
#print axioms Setup.facts_of_agrees

end Graviterra.ScalarTable
end

end ScalarGenericSwap

section ScalarJointCriterion

/-!
# Graviterra — exact one-variable criterion for a completed exchange

For an orbit and an ordinary comparison, the following are equivalent.
The candidate has the generic one-operator rank profile. All joint unary
tests agree in both orders. There is a rank-preserving involution of the
completed joint diagram fixing every old predicate. The implication to
one-variable agreement uses actual ranks, without assuming that arbitrary
vector-space isomorphisms of the old predicates preserve new ranks.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarPairs ScalarTable Hat
section
variable {V I J K : Type} [AddCommGroup V] [Fintype I] [Fintype J] [Fintype K]
  {D : Old V} {P : Set (I → V)} {X : V →+ V}

theorem response_in (hp : D.has P) (hx : D.has (ScalarTerms.graph X))
    (i o : J → I) (k : K → I) : D.has (response P i o k X) := by
  let f (j : J) (b : Bool) := if b then o j else i j
  have h : D.has (part (residual i o X) P) := by
    have t := D.cap hp (D.all (fun j => {v | v ∘ f j ∈ ScalarTerms.graph X})
      (fun j => D.pull (f j) hx))
    convert t using 1
    ext v
    simp only [part,mem_ofPred_eq,mem_inter_iff,res_zero]
    apply and_congr_right
    intro _
    exact forall_congr' (fun _ => eq_comm)
  have r := D.project (I := K) (J := I) (D.cap (D.pull Sum.inr h)
    (D.pull Sum.swap (select_has D k)))
  convert r using 1
  ext v
  exact ⟨fun ⟨u,hu,e⟩ => ⟨u,hu,e.symm⟩,fun ⟨u,hu,e⟩ => ⟨u,hu,e.symm⟩⟩
end

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S} {g : Space S ≃ₗ[ℚ] Space S}
  {E : Type} {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}

theorem Motion.agrees (hg : Motion D (pairOp X Y) g) (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : Agrees (ranked S) D X Y := by
  intro I J K _ _ _ P hp i o k
  have hr : Full (ambient S) D (pairOp X Y) (response P i o k X) :=
    ⟨response_in (hd hp) hx i o k,ScalarClosed.exact_point _
      (response_in (D := finite D (pairOp X Y)) (includes _ hp)
        (adjoins D (pairOp X Y) false) i o k)⟩
  have eq : translate g (response P i o k X) = response P i o k Y :=
    act_response (L := g.toAddEquiv) (X := X) (Y := Y) (hg.fixed hp) (hg.exchange false) i o k
  have e := hg.rank hr
  rw [eq] at e
  exact e.symm

theorem same_iff_motion (hd : InAmbient (ambient S) D) (lin : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    SameRanks (ranked S) D (pairOp X Y) ↔ ∃ g, Motion D (pairOp X Y) g := by
  constructor
  · intro hr
    have ht : Facts (ambient S) D (pairOp X Y) :=
      ⟨hd,fun b => by cases b; exact hx; exact hy,hr⟩
    obtain ⟨j,hj,_⟩ := exists_motion ht lin
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩ n P hp
  have mem : Full (ambient S) D (pairOp X Y) (see X Y P) :=
    ⟨(ambient S).alg.observe (hd hp) hx hy,ScalarClosed.exact_point _
      ⟨two (pairOp X Y) P,⟨_,_,hp,rfl⟩,rfl⟩⟩
  have eq : translate j (see X Y P) = see Y X P :=
    act_observation (L := j.toAddEquiv) (X := X) (Y := Y) (X' := Y) (Y' := X)
      P (hj.fixed hp) (hj.exchange false) (hj.exchange true)
  have e := hj.rank mem
  rw [eq] at e
  change (ranked S).G.d (see Y X P) = (ranked S).G.d (see X Y P) at e
  rw [(ranks S).one ((ambient S).alg.observe (hd hp) hy hx),
    (ranks S).one ((ambient S).alg.observe (hd hp) hx hy)] at e
  exact e.symm

variable (M : Setup (ambient S) D C q U) (l : WithLinear D ℚ)
  (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))

include M l oldq

theorem swap_iff (c : E) :
    Agrees (ranked S) D (U 0) (C c) ↔ ∃ g, Motion D (pairOp (U 0) (C c)) g := by
  constructor
  · intro a
    obtain ⟨g,hg,_⟩ := exists_motion (M.facts_of_agrees oldq a) l
    exact ⟨g,hg⟩
  rintro ⟨_,hg⟩
  exact hg.agrees M.old (M.full.has (.inr 0))

theorem same_iff (c : E) :
    SameRanks (ranked S) D (pairOp (U 0) (C c)) ↔ Agrees (ranked S) D (U 0) (C c) :=
  (same_iff_motion M.old l (M.full.has (.inr 0)) (M.ordinary.has c)).trans
    (swap_iff M l oldq c).symm

theorem small (sep : ScalarTable.Dense (ranked S) D) :
    {c | ¬ Agrees (ranked S) D (U 0) (C c)}.Countable := by
  apply (countable_exceptions M sep).mono
  intro c hc hr
  exact hc ((same_iff M l oldq c).mp hr)

#print axioms response_in
#print axioms Motion.agrees
#print axioms same_iff_motion
#print axioms swap_iff
#print axioms same_iff
#print axioms small

end Graviterra.ScalarJoint
end

end ScalarJointCriterion

section ScalarSingleMotion

/-!
# Graviterra — exact classification by the one-operator profile

For arbitrary arithmetic endomorphisms X and Y, agreement of all scores
is equivalent to a rational linear change of coordinates carrying X to Y,
keeping all old predicates, and inducing an onto rank isometry between
the least completed diagrams obtained by adjoining their respective graphs.
The result does not assume a scalar field action by these operators.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set Hat ScalarTerms ScalarPairs ScalarTable Cardinal
open scoped Cardinal
open ScalarJoint (translate)
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S} {g : Space S ≃ₗ[ℚ] Space S}

structure Motion (D : Old (Space S)) (X Y : Space S →+ Space S)
    (g : Space S ≃ₗ[ℚ] Space S) : Prop where
  maps : ∀ x, g (X x) = Y (g x)
  fixed : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P → translate g P = P
  forward : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Full (ambient S) D X P →
    Full (ambient S) D Y (translate g P)
  backward : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Full (ambient S) D Y P →
    Full (ambient S) D X (translate g.symm P)
  rank : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Full (ambient S) D X P →
    Hat.rank (translate g P) = Hat.rank P

theorem Implements.reverse (hg : Implements ℚ (ambient S) D X Y g) :
    Implements ℚ (ambient S) D Y X g.symm := by
  intro I _ P hp u
  have h := hg hp.symm (g.symm ∘ u)
  have e : g ∘ (g.symm ∘ u) = u := funext fun _ => g.apply_symm_apply _
  rw [e] at h
  exact h.symm

theorem Implements.closed (h : Match (ambient S) D X Y) (hg : Implements ℚ (ambient S) D X Y g)
    {I : Type} [Fintype I] {P : Set (I → Space S)} (hp : Full (ambient S) D X P) :
    Full (ambient S) D Y (translate g P) ∧ Hat.rank (translate g P) = Hat.rank P := by
  obtain ⟨Q,hq,rfl⟩ := (full_iff h).mp hp
  rw [translate,hg.setwise hq]
  exact ⟨hq.symm.full,(hq.rank (ranks S) h).symm⟩

theorem Implements.motion (h : Match (ambient S) D X Y) (hg : Implements ℚ (ambient S) D X Y g) :
    Motion D X Y g where
  maps := hg.maps h
  fixed hp := hg.setwise (Formula.limits h (Formula.fixed hp))
  forward hp := (hg.closed h hp).1
  backward hp := (Implements.closed h.symm (Implements.reverse hg) hp).1
  rank hp := (hg.closed h hp).2

theorem exists_motion (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y))
    (a : Agrees (ranked S) D X Y) :
    ∃ g, Motion D X Y g ∧ Implements ℚ (ambient S) D X Y g := by
  have h : Match (ambient S) D X Y := ⟨hd,hx,hy,a⟩
  obtain ⟨j,hj⟩ := implement (ranks S) h ℚ l aleph0_lt_continuum (space_sum S)
  exact ⟨j,hj.motion h,hj⟩

variable {I : Type} [Fintype I] {P Q : Set (I → Space S)}

omit [Fintype I] in
theorem translate_inverse (g : Space S ≃ₗ[ℚ] Space S) (P : Set (I → Space S)) :
    translate g (translate g.symm P) = P := by
  have e : (fun v : I → Space S => g ∘ v) ∘ (fun v => g.symm ∘ v) = id :=
    funext fun _ => funext fun _ => g.apply_symm_apply _
  rw [translate,translate,Set.image_image]
  exact (congrArg (fun f => f '' P) e).trans (Set.image_id _)

theorem Motion.onto (hg : Motion D X Y g) (hp : Full (ambient S) D Y P) :
    ∃ Q, Full (ambient S) D X Q ∧ translate g Q = P :=
  ⟨translate g.symm P,hg.backward hp,translate_inverse g P⟩

theorem Motion.iff (hg : Motion D X Y g) :
    Full (ambient S) D Y (translate g P) ↔ Full (ambient S) D X P := by
  refine ⟨fun h => ?_,hg.forward⟩
  have a := hg.backward h
  have e : translate g.symm (translate g P) = P := translate_inverse g.symm P
  rwa [e] at a

theorem Motion.isometry (hg : Motion D X Y g) (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (hp : Full (ambient S) D X P)
    (hq : Full (ambient S) D X Q) :
    Hat.gap (translate g P) (translate g Q) = Hat.gap P Q := by
  have hcap : Full (ambient S) D X (P ∩ Q) := (complete (ranks S) hd hx).cap hp hq
  have inj : Injective (fun v : I → Space S => g ∘ v) :=
    fun _ _ e => funext fun i => g.injective (congrFun e i)
  have he : translate g P ∩ translate g Q = translate g (P ∩ Q) :=
    (Set.image_inter inj).symm
  unfold Hat.gap
  rw [he,hg.rank hp,hg.rank hq,hg.rank hcap]

theorem Motion.agrees (hg : Motion D X Y g) (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : Agrees (ranked S) D X Y := by
  intro A J K _ _ _ R hr i o k
  have mem : Full (ambient S) D X (response R i o k X) :=
    ScalarJoint.response_in (D := complete (ranks S) hd hx)
      (extend (ranks S) hd hx hr) (names (ranks S) hd hx) i o k
  have eq : translate g (response R i o k X) = response R i o k Y :=
    act_response (L := g.toAddEquiv) (X := X) (Y := Y) (hg.fixed hr) hg.maps i o k
  have e := hg.rank mem
  rw [eq] at e
  exact e.symm

theorem agrees_iff_motion (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    Agrees (ranked S) D X Y ↔ ∃ g, Motion D X Y g := by
  constructor
  · intro a
    obtain ⟨j,hj,_⟩ := exists_motion hd l hx hy a
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩
  exact hj.agrees hd hx

#print axioms Implements.motion
#print axioms exists_motion
#print axioms Motion.onto
#print axioms Motion.iff
#print axioms Motion.isometry
#print axioms Motion.agrees
#print axioms agrees_iff_motion

end Graviterra.ScalarSingle
end

end ScalarSingleMotion

section ScalarSingleCanonical

/-!
# Graviterra — a canonical map of the completed diagrams

The implementing rational linear map need not be unique. Its action on
the completed predicates is forced. Every implementing rank isometry
induces the same equivalence in each finite arity.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set Hat ScalarTerms ScalarPairs ScalarTable
open ScalarJoint (translate)
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S} {g j : Space S ≃ₗ[ℚ] Space S}
  {I : Type} [Fintype I] {P : Pair (Space S) I}

theorem Motion.formula (hg : Motion D X Y g) (hp : Formula D X Y P) :
    translate g (P false) = P true := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  rw [a,b]
  exact act_observation (L := g.toAddEquiv) (X := X) (Y := X) (X' := Y) (Y' := Y)
    R (hg.fixed hr) hg.maps hg.maps

theorem Motion.limits (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (hp : Limits (ambient S) D X Y P) :
    translate g (P false) = P true := by
  let Q : Pair (Space S) I := fun b => if b then translate g (P false) else P false
  have hq : Limits (ambient S) D X Y Q := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact hp.has false
      exact (hg.forward hp.full).1
    intro ε hε
    obtain ⟨R,hr,d⟩ := hp.approx ε hε
    refine ⟨R,hr,?_⟩
    rintro (_|_)
    · exact d false
    have eq := hg.isometry h.incl h.left hp.full (hr.limits h).full
    rw [hg.formula hr] at eq
    exact eq.trans_lt (d false)
  exact congrFun (hq.unique (ranks S) h hp rfl) true

theorem Motion.implements (h : Match (ambient S) D X Y) (hg : Motion D X Y g) :
    Implements ℚ (ambient S) D X Y g := by
  intro J _ Q hq u
  rw [← hg.limits h hq]
  have inj : Injective (fun v : J → Space S => g ∘ v) :=
    fun _ _ e => funext fun i => g.injective (congrFun e i)
  constructor
  · exact fun a => ⟨u,a,rfl⟩
  rintro ⟨v,hv,e⟩
  exact (inj e) ▸ hv

theorem Motion.unique (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (hj : Motion D X Y j)
    {A : Set (I → Space S)} (ha : Full (ambient S) D X A) : translate g A = translate j A := by
  obtain ⟨R,hr,rfl⟩ := (full_iff h).mp ha
  exact (hg.limits h hr).trans (hj.limits h hr).symm

abbrev Diagram (D : Old (Space S)) (X : Space S →+ Space S) (I : Type) :=
  {A : Set (I → Space S) // Full (ambient S) D X A}

def Motion.equiv (hg : Motion D X Y g) (I : Type) [Fintype I] :
    Diagram D X I ≃ Diagram D Y I where
  toFun A := ⟨translate g A.val,hg.forward A.property⟩
  invFun B := ⟨translate g.symm B.val,hg.backward B.property⟩
  left_inv A := Subtype.ext (translate_inverse g.symm A.val)
  right_inv B := Subtype.ext (translate_inverse g B.val)

theorem Motion.equiv_unique (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (hj : Motion D X Y j) :
    hg.equiv I = hj.equiv I :=
  Equiv.ext fun A => Subtype.ext (hg.unique h hj A.property)

theorem Motion.equiv_metric (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (A B : Diagram D X I) :
    Hat.gap (hg.equiv I A).val (hg.equiv I B).val = Hat.gap A.val B.val :=
  hg.isometry h.incl h.left A.property B.property

#print axioms Motion.limits
#print axioms Motion.implements
#print axioms Motion.unique
#print axioms Motion.equiv_unique
#print axioms Motion.equiv_metric

end Graviterra.ScalarSingle
end

end ScalarSingleCanonical

section ShearDyadicLift

/-!
# Graviterra — lifting a dyadic integer polynomial at a finite depth

A nonzero leading coefficient has a nonzero residue at some depth k.
At every depth N ≥ k the integer lifts of the coefficients preserve the
degree exactly. Evaluation commutes with taking these representatives
when the two coefficient actions agree at this depth.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Graviterra.Dyadic Polynomial

def repr (N : ℕ) (a : Int2) : ℤ := (ev N a).val

def truncate (N : ℕ) (p : Int2[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (repr N (p.coeff i)) * X ^ i

lemma repr_ne_zero {k N : ℕ} {a : Int2} (h : ev k a ≠ 0) (le : k ≤ N) :
    repr N a ≠ 0 := by
  apply Int.natCast_ne_zero.mpr
  intro e
  apply h
  rw [← lift_val le a, e, Nat.cast_zero]

lemma coeff_truncate (N : ℕ) (p : Int2[X]) (i : ℕ) :
    (truncate N p).coeff i = repr N (p.coeff i) := by
  rw [truncate, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : i ≤ p.natDegree
  · simp [h]
  have e := coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)
  simp [h,e,repr]

lemma degree {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0) (le : k ≤ N) :
    (truncate N p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_truncate,coeff_eq_zero_of_natDegree_lt hi]
    simp [repr]
  rw [coeff_truncate,coeff_natDegree]
  exact repr_ne_zero h le

lemma leading {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0) (le : k ≤ N) :
    (truncate N p).leadingCoeff = repr N p.leadingCoeff := by
  rw [← coeff_natDegree,degree h le,coeff_truncate,coeff_natDegree]

lemma evaluation {A : Type*} [Ring A] (N : ℕ) (f : Int2[X] →+* A) (g : ℤ[X] →+* A)
    (hc : ∀ a, f (C a) = g (C (repr N a))) (hx : f X = g X) (p : Int2[X]) :
    f p = g (truncate N p) := by
  have h := congrArg f p.as_sum_range_C_mul_X_pow
  simp only [map_sum,map_mul,hc,hx,map_pow] at h
  simpa only [truncate,map_sum,map_mul,map_pow] using h

#print axioms coeff_truncate
#print axioms degree
#print axioms leading
#print axioms evaluation

end Graviterra.Shear.DyadicLift
end

end ShearDyadicLift

section ShearGrade

/-!
# Graviterra — a leading-degree comparison over finite abelian groups

Allow arbitrary torsion. For a homogeneous endomorphism A of degree d, select
one input for each output independently in each grade. Adding lower-degree
terms to A is injective on the selected inputs by descending induction. Hence
the lower-degree terms cannot reduce the image size.
-/

noncomputable section
namespace Graviterra.Shear

/-- A family of independent grade coordinates, supported below h. We need
only simultaneous prescription of the coordinates, not idempotence. -/
structure Grading (V : Type*) [AddCommGroup V] (h : ℕ) where
  pr : ℕ → AddMonoid.End V
  high : ∀ i, h ≤ i → ∀ x, pr i x = 0
  joint : ∀ x y, (∀ i, pr i x = pr i y) → x = y
  fill : ∀ f : ℕ → V, ∃ x, ∀ i, pr i x = pr i (f i)

namespace Grading
variable {V : Type*} [AddCommGroup V] {h d : ℕ} (G : Grading V h)

structure Homogeneous (A : AddMonoid.End V) (d : ℕ) : Prop where
  up : ∀ i x, G.pr (i+d) (A x) = A (G.pr i x)
  low : ∀ i, i < d → ∀ x, G.pr i (A x) = 0

/-- The readout in grade i+d uses only inputs strictly above grade i. -/
def Lower (C : AddMonoid.End V) (d : ℕ) : Prop :=
  ∀ i x y, (∀ j, i < j → G.pr j x = G.pr j y) →
    G.pr (i+d) (C x) = G.pr (i+d) (C y)

variable {G} {A C : AddMonoid.End V}

/-- Independent preimage choices in each grade. -/
theorem select (ha : G.Homogeneous A d) :
    ∃ s : A.range → V,
      (∀ z i, A (G.pr i (s z)) = G.pr (i+d) z.val) ∧
      ∀ z w i, G.pr (i+d) z.val = G.pr (i+d) w.val → G.pr i (s z) = G.pr i (s w) := by
  classical
  let pick (i : ℕ) (y : V) := if h : ∃ x, A (G.pr i x) = y then h.choose else 0
  choose s hs using fun z : A.range => G.fill (fun i => pick i (G.pr (i+d) z.val))
  refine ⟨s,?_,fun z w i he => ?_⟩
  · intro z i
    let y := G.pr (i+d) z.val
    have hy : ∃ x, A (G.pr i x) = y := by
      obtain ⟨x,hx⟩ := z.property
      exact ⟨x, (ha.up i x).symm.trans (congrArg (G.pr (i+d)) hx)⟩
    rw [hs]
    exact (show A (G.pr i (pick i y)) = y by simp only [pick, dite_eq_left hy, hy.choose_spec])
  rw [hs, hs, he]

theorem image_le [Finite V] (ha : G.Homogeneous A d) (hc : G.Lower C d) :
    Nat.card A.range ≤ Nat.card (A+C).range := by
  obtain ⟨s,hs,he⟩ := select ha
  let f : A.range → (A+C).range := fun z => ⟨(A+C) (s z),s z,rfl⟩
  have hf : Function.Injective f := by
    intro z w e
    have e' : A (s z) + C (s z) = A (s w) + C (s w) := congrArg Subtype.val e
    have equal (k i : ℕ) (hi : h ≤ i+k) : G.pr i (s z) = G.pr i (s w) := by
      induction k generalizing i with
      | zero => rw [G.high i hi, G.high i hi]
      | succ k ih =>
        have hd := hc i (s z) (s w) (fun j hj => ih j (by omega))
        have eq := congrArg (G.pr (i+d)) e'
        rw [map_add,map_add,hd,add_left_inj,ha.up,ha.up,hs,hs] at eq
        exact he _ _ _ eq
    apply Subtype.ext
    apply G.joint
    intro j
    by_cases hl : j < d
    · obtain ⟨x,hx⟩ := z.property
      obtain ⟨y,hy⟩ := w.property
      erw [← hx,← hy,ha.low _ hl,ha.low _ hl]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
    rw [← hs,← hs,equal h i (by omega)]
  exact Nat.card_le_card_of_injective f hf

theorem card_map [Finite V] (D : AddMonoid.End V) :
    Nat.card V = Nat.card D.range * null D := by
  rw [null,← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D).toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.ker

theorem null_le [Finite V] (ha : G.Homogeneous A d) (hc : G.Lower C d) :
    null (A+C) ≤ null A := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := A.range))
  rw [← card_map A, card_map (A+C)]
  exact Nat.mul_le_mul_right _ (image_le ha hc)

#print axioms select
#print axioms image_le
#print axioms null_le

end Grading
end Graviterra.Shear
end

end ShearGrade

section ShearGradedStage

/-!
# Graviterra — the integral grading of the tensor shear

On a plane, replacing (x,y) by (Ax,y) turns its new off-diagonal block 2A
into 2 times the identity. Extend the grading on the first coordinate and
shift it by one on the second. This recursive construction uses neither a
field nor a diagonal-form theorem.
-/

noncomputable section
namespace Graviterra.Shear.Grading
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {h : ℕ}

def base (V : Type*) [AddCommGroup V] : Grading V 1 where
  pr i := if i = 0 then 1 else 0
  high i hi _ := by simp [Nat.ne_of_gt hi]
  joint _ _ eq := by simpa using eq 0
  fill f := ⟨f 0,fun i => by cases i <;> simp⟩

def pad (G : Grading V h) : Grading V (h+1) where
  pr := G.pr
  high i hi := G.high i (le_trans (Nat.le_succ h) hi)
  joint := G.joint
  fill := G.fill

def next (G : Grading V h) : Grading V (h+1) where
  pr
    | 0 => 0
    | i+1 => G.pr i
  high i hi := by
    cases i with
    | zero => omega
    | succ i => exact G.high i (Nat.le_of_succ_le_succ hi)
  joint x y e := G.joint x y (fun i => e (i+1))
  fill f := by
    obtain ⟨x,hx⟩ := G.fill (fun i => f (i+1))
    exact ⟨x,fun i => by cases i with | zero => rfl | succ i => exact hx i⟩

def prod (G : Grading V h) (H : Grading W h) : Grading (V × W) h where
  pr i := diag (G.pr i) (H.pr i)
  high i hi x := Prod.ext (G.high i hi x.1) (H.high i hi x.2)
  joint x y he := Prod.ext
    (G.joint x.1 y.1 (fun i => congrArg Prod.fst (he i)))
    (H.joint x.2 y.2 (fun i => congrArg Prod.snd (he i)))
  fill f := by
    obtain ⟨x,hx⟩ := G.fill (fun i => (f i).1)
    obtain ⟨y,hy⟩ := H.fill (fun i => (f i).2)
    exact ⟨(x,y),fun i => Prod.ext (hx i) (hy i)⟩

def pull (G : Grading W h) (e : V ≃+ W) : Grading V h where
  pr i := e.symm.toAddMonoidHom.comp ((G.pr i).comp e.toAddMonoidHom)
  high i hi x := by
    change e.symm (G.pr i (e x)) = _
    rw [G.high i hi, map_zero]
  joint x y he := e.injective (G.joint (e x) (e y) (fun i => e.symm.injective (he i)))
  fill f := by
    obtain ⟨y,hy⟩ := G.fill (fun i => e (f i))
    refine ⟨e.symm y,fun i => ?_⟩
    change e.symm (G.pr i (e (e.symm y))) = e.symm (G.pr i (e (f i)))
    rw [e.apply_symm_apply,hy]

variable {G : Grading V h} {H : Grading W h}
  {A : AddMonoid.End V} {B : AddMonoid.End W}

theorem Homogeneous.pull (hb : H.Homogeneous B 1) (e : V ≃+ W)
    (he : ∀ x, e (A x) = B (e x)) : (H.pull e).Homogeneous A 1 where
  up i x := by
    change e.symm (H.pr _ (e (A x))) = A (e.symm (H.pr _ (e x)))
    apply e.injective
    rw [e.apply_symm_apply, he, he, e.apply_symm_apply, hb.up]
  low i hi x := by
    change e.symm (H.pr i (e (A x))) = 0
    rw [he,hb.low _ hi,map_zero]

theorem Homogeneous.diagonal (ha : G.Homogeneous (A-1) 1)
    (hb : H.Homogeneous (B-1) 1) : (G.prod H).Homogeneous (diag A B - 1) 1 where
  up i x := Prod.ext (ha.up i x.1) (hb.up i x.2)
  low i hi x := Prod.ext (ha.low i hi x.1) (hb.low i hi x.2)

theorem Homogeneous.raised (ha : G.Homogeneous A 1) :
    (G.pad.prod G.next).Homogeneous (pair A 2) 1 where
  up i z := by
    refine Prod.ext (ha.up i z.1) ?_
    change G.pr i (A z.2 + 2 • z.1) = A (G.next.pr i z.2) + 2 • G.pr i z.1
    rw [map_add, map_nsmul]
    cases i with
    | zero =>
      change G.pr 0 (A z.2) + _ = A 0 + _
      rw [ha.low _ (by decide), map_zero]
    | succ i => rw [ha.up]; rfl
  low i hi x := by
    have h0 : i = 0 := by omega
    subst i
    exact Prod.ext (ha.low _ hi x.1) rfl

theorem Homogeneous.plane_shift (ha : G.Homogeneous (A-1) 1)
    (hi : Function.Bijective A) :
    ∃ H : Grading (V × V) (h+1), H.Homogeneous (plane A - 1) 1 := by
  let e := (AddEquiv.ofBijective A hi).prodCongr (AddEquiv.refl V)
  refine ⟨_,ha.raised.pull e ?_⟩
  intro x
  apply Prod.ext
  · change A (A x.1 - x.1) = A (A x.1) - A x.1
    rw [map_sub]
  change A x.2 + 2 • A x.1 - x.2 = A x.2 - x.2 + 2 • A x.1
  rw [sub_add_eq_add_sub]

theorem Homogeneous.slot_shift (ha : G.Homogeneous (A-1) 1)
    (hi : Function.Bijective A) :
    ∃ H : Grading (Oct V) (h+1), H.Homogeneous (slot A - 1) 1 := by
  obtain ⟨H,hh⟩ := ha.plane_shift hi
  have hb : G.pad.Homogeneous (A-1) 1 := ⟨ha.up,ha.low⟩
  have hc := (hb.diagonal hb).diagonal hh
  exact ⟨_,hc.diagonal hc⟩

theorem graded_stage (N m : ℕ) :
    ∃ G : Grading (Stage N m) (m+1), G.Homogeneous (U N m - 1) 1 := by
  induction m with
  | zero =>
    change ∃ G : Grading (Stage N 0) 1, G.Homogeneous (1-1) 1
    rw [sub_self]
    exact ⟨base _,fun _ _ => by simp,fun _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨G,hg⟩ := ih
    exact hg.slot_shift (U_bij N m)

#print axioms Homogeneous.plane_shift
#print axioms graded_stage

end Graviterra.Shear.Grading
end

end ShearGradedStage

section ShearLeading

/-!
# Graviterra — identity minimizes the finite scalar distance

For every finite depth and slot count, the identity shift gives a smallest
image among all scalar shifts. The stronger polynomial comparison bounds
the kernel by the kernel of the leading homogeneous term, including its
integer coefficient.
-/

noncomputable section
namespace Graviterra.Shear
open Polynomial

namespace Grading
variable {V : Type*} [AddCommGroup V] {h k d : ℕ} {G : Grading V h}
  {A B : AddMonoid.End V}

theorem Homogeneous.pow (ha : G.Homogeneous A 1) (k : ℕ) :
    G.Homogeneous (A^k) k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ _ => rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    rw [pow_succ']
    constructor
    · intro i x
      change G.pr (i+k+1) (A ((A^k) x)) = A ((A^k) (G.pr i x))
      rw [ha.up,ih.up]
    intro i hi x
    change G.pr i (A ((A^k) x)) = 0
    cases i with
    | zero => exact ha.low 0 (by decide) _
    | succ i => rw [ha.up, ih.low _ (Nat.lt_of_succ_lt_succ hi), map_zero]

theorem Homogeneous.coeff (ha : G.Homogeneous A k) (a : ℤ) :
    G.Homogeneous ((a : AddMonoid.End V) * A) k where
  up i x := by
    change G.pr (i+k) (a • A x) = a • A (G.pr i x)
    rw [map_zsmul, ha.up]
  low i hi x := by
    change G.pr i (a • A x) = 0
    rw [map_zsmul, ha.low _ hi, smul_zero]

theorem Homogeneous.lower (ha : G.Homogeneous A k) (hk : k < d) :
    G.Lower A d := by
  intro i x y he
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (show k ≤ i+d by omega)
  rw [hj, ha.up, ha.up, he j (by omega)]

theorem Lower.add (ha : G.Lower A d) (hb : G.Lower B d) : G.Lower (A+B) d := by
  intro i x y h
  change G.pr (i+d) (A x + B x) = G.pr (i+d) (A y + B y)
  rw [map_add, map_add, ha _ _ _ h, hb _ _ _ h]

theorem Lower.sum (f : ℕ → AddMonoid.End V) (s : Finset ℕ)
    (hf : ∀ i ∈ s, G.Lower (f i) d) : G.Lower (∑ i ∈ s, f i) d := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ _ _ _ => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem leading [Finite V] (ha : G.Homogeneous A 1) (p : ℤ[X]) :
    null (aeval A p) ≤ null ((p.leadingCoeff : AddMonoid.End V) * A^p.natDegree) := by
  let f (i : ℕ) := (p.coeff i : AddMonoid.End V) * A^i
  have he : aeval A p = (p.leadingCoeff : AddMonoid.End V) * A^p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, f i := by
    have h := congrArg (aeval A) p.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ_comm] at h
    simp only [map_add, map_mul, aeval_C, map_pow, aeval_X, map_sum, coeff_natDegree] at h
    exact h
  rw [he]
  refine null_le ((ha.pow _).coeff _) (Lower.sum f _ ?_)
  intro i hi
  exact ((ha.pow i).coeff _).lower (Finset.mem_range.mp hi)

end Grading

theorem stage_leading (N m : ℕ) (p : ℤ[X]) :
    null (aeval (U N m) p) ≤
      null ((p.leadingCoeff : AddMonoid.End (Stage N m)) * (U N m - 1)^p.natDegree) := by
  obtain ⟨G,hg⟩ := Grading.graded_stage N m
  have h := Grading.leading hg (p.comp (X + C 1))
  rw [aeval_comp, map_add, aeval_X, aeval_C, map_one, sub_add_cancel,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; decide : (X + C (1:ℤ)).natDegree ≠ 0),
    leadingCoeff_X_add_C, one_pow, mul_one, natDegree_comp, natDegree_X_add_C,
    mul_one] at h
  exact h

theorem identity_null_max (N m : ℕ) (a : ℤ) :
    null (U N m - (a : AddMonoid.End (Stage N m))) ≤ null (U N m - 1) := by
  have h := stage_leading N m (X - C a)
  rw [map_sub, aeval_X, aeval_C, leadingCoeff_X_sub_C, Int.cast_one,
    natDegree_X_sub_C, pow_one, one_mul] at h
  exact h

theorem identity_minimum (N m : ℕ) (a : ℤ) :
    Nat.card (U N m - 1).range ≤
      Nat.card (U N m - (a : AddMonoid.End (Stage N m))).range := by
  let B := U N m - (a : AddMonoid.End (Stage N m))
  apply Nat.le_of_mul_le_mul_right _ (null_pos B)
  refine (Nat.mul_le_mul_left _ (identity_null_max N m a)).trans_eq ?_
  rw [← Grading.card_map, ← Grading.card_map]

#print axioms stage_leading
#print axioms identity_null_max
#print axioms identity_minimum

end Graviterra.Shear
end

end ShearLeading

section ShearDyadicEstimate

/-!
# Graviterra — finite estimates for nonzero dyadic integer polynomials

A leading coefficient visible at depth k costs at most k bits of kernel
per word at every subsequent depth. The rest of the bound depends only
on the degree. In particular all lower coefficients may vary with depth.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Graviterra.Dyadic Polynomial Filter Topology

private lemma via_annihilator {V : Type} [AddCommGroup V] [IsAddCyclic V] [Finite V]
    {a b : ℕ} (hb : 0 < b) (h : ∀ x : V, a • x = 0 → b • x = 0) :
    null (a : AddMonoid.End V) ≤ b := by
  have hin : (a : AddMonoid.End V).ker ≤ (b : AddMonoid.End V).ker := fun x => h x
  exact (Nat.card_le_card_of_injective (Set.inclusion hin) (Set.inclusion_injective hin)).trans
    (cyclic_torsion (V := V) hb)

lemma residue_torsion {k : ℕ} {a : Int2} (h : ev k a ≠ 0) (N : ℕ) :
    null ((ev N a).val : AddMonoid.End (Res N)) ≤ 2^k := by
  obtain ⟨r,hr⟩ := cofactor h N
  apply via_annihilator (by positivity)
  intro x hx
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val] at hx
  rw [nsmul_eq_mul, ← hr, mul_comm (ev N a), mul_assoc, hx, mul_zero]

lemma scalar_count {k : ℕ} {a : Int2} (h : ev k a ≠ 0) (N m : ℕ) :
    null (repr N a : AddMonoid.End (Stage N m)) ≤ (2^k)^(8^m) := by
  rw [repr, Int.cast_natCast]
  induction m with
  | zero =>
    rw [pow_zero, pow_one]
    exact residue_torsion h N
  | succ m ih =>
    change null ((ev N a).val : AddMonoid.End (Oct (Stage N m))) ≤ _
    rw [null_nsmul_oct, pow_succ 8 m, pow_mul]
    exact Nat.pow_le_pow_left ih 8

theorem count {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0)
    (le : k ≤ N) (m : ℕ) :
    null (aeval (U N m) (truncate N p)) ≤
      (2^k)^(8^m) * null (U N m - 1)^p.natDegree := by
  refine (stage_leading _ _ _).trans ?_
  rw [leading h le, degree h le]
  exact (null_mul_le _ _).trans (Nat.mul_le_mul (scalar_count h _ _) (null_pow_le _ _))

theorem estimate {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0)
    (le : k ≤ N) (m : ℕ) :
    defect (aeval (U N m) (truncate N p)) ≤
      Real.log (2^k) / (N * Real.log 2) + p.natDegree * defect (U N m - 1) := by
  have hpos := null_pos (U N m - 1)
  have e := Real.log_le_log (Nat.cast_pos.mpr (null_pos _))
    (Nat.cast_le.mpr (count h le m) : (_ : ℝ) ≤ _)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  rw [Real.log_mul (by positivity) (by positivity)] at e
  simp only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at e
  unfold defect
  apply (div_le_div_of_nonneg_right e (Real.log_natCast_nonneg _)).trans_eq
  rw [add_div, mul_div_assoc (p.natDegree : ℝ), log_card_stage,
    mul_div_mul_left _ _ (by positivity), Real.log_pow]
  rfl

/-- Uniformity in every coefficient except the depth witness for the leading
one. The polynomial and all its other coefficients may change at every step. -/
theorem decay {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {d k : ℕ} {p : ι → Int2[X]}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (hp : ∀ᶠ i in l, ev k (p i).leadingCoeff ≠ 0 ∧ (p i).natDegree ≤ d) :
    Tendsto (fun i => defect (aeval (U (N i) (m i)) (truncate (N i) (p i)))) l (𝓝 0) := by
  have h₁ : Tendsto (fun i => defect (U (N i) (m i) - 1)) l (𝓝 0) := by
    simpa only [Int.cast_one] using shift_tendsto hN hm (fun _ => 1)
  have hn : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₂ : Tendsto (fun i => Real.log (2^k) / (N i * Real.log 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn.atTop_mul_const (Real.log_pos one_lt_two))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, zero_add] using h₂.add (h₁.const_mul (d : ℝ)))
    (Eventually.of_forall fun _ => defect_nonneg _) ?_
  filter_upwards [hN.eventually (eventually_ge_atTop k),hp] with i le hi
  exact (estimate hi.1 le (m i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.2) (defect_nonneg _)))

theorem tendsto {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop) {p : Int2[X]} (hp : p ≠ 0) :
    Tendsto (fun i => defect (aeval (U (N i) (m i)) (truncate (N i) p))) l (𝓝 0) := by
  obtain ⟨k,hk⟩ := witness (leadingCoeff_ne_zero.mpr hp)
  exact decay (p := fun _ => p) hN hm (Eventually.of_forall fun _ => ⟨hk,le_rfl⟩)

#print axioms residue_torsion
#print axioms scalar_count
#print axioms count
#print axioms estimate
#print axioms decay
#print axioms tendsto

end Graviterra.Shear.DyadicLift
end

end ShearDyadicEstimate

section ShearDyadicEval

/-!
# Graviterra — evaluating polynomials with dyadic integer coefficients

The quotient image of the finite evaluation is the literal polynomial in
the operator. The two endomorphism rings can be noncommutative. The only
commutations needed are between the given operator and scalar multipliers.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Graviterra.Dyadic Polynomial Hat Function Filter Topology
variable {S : Hat.System} (B : Dyadic.Alphabet S) (T : Operators S)

lemma stage_commutes (a : Int2) : Commute (Dyadic.stage B a) T := by
  exact funext fun n => (Nat.cast_commute (ev (B.depth n) a).val (T n)).eq

def finiteEval : Int2[X] →+* Operators S :=
  eval₂RingHom' (Dyadic.stage B) T (stage_commutes B T)

lemma finite_C (a : Int2) : finiteEval B T (C a) = Dyadic.stage B a :=
  eval₂_C _ _

lemma finite_X : finiteEval B T X = T := eval₂_X _ _

theorem finite_eq (p : Int2[X]) (n : ℕ) :
    finiteEval B T p n = aeval (T n) (truncate (B.depth n) p) := by
  let f := (Pi.evalRingHom (fun j => AddMonoid.End (S.V j)) n).comp (finiteEval B T)
  let g := (aeval (R := ℤ) (T n)).toRingHom
  refine evaluation (B.depth n) f g ?_ ?_ p
  · intro a
    change finiteEval B T (C a) n = aeval (T n) (C _)
    rw [finite_C, aeval_C]
    change ((ev (B.depth n) a).val : AddMonoid.End (S.V n)) = (repr (B.depth n) a : AddMonoid.End (S.V n))
    rw [repr, Int.cast_natCast]
  change finiteEval B T X n = aeval (T n) X
  rw [finite_X,aeval_X]

def integralEval : Int2[X] →+* AddMonoid.End (Space S) := (liftEnd S).comp (finiteEval B T)

lemma integral_C (a : Int2) : integralEval B T (C a) = integral B a := by
  rw [integralEval,RingHom.comp_apply,finite_C]
  rfl

lemma integral_X : integralEval B T X = liftEnd S T := by
  rw [integralEval,RingHom.comp_apply,finite_X]

lemma integral_commutes (a : Int2) : Commute (integral B a) (liftEnd S T) := by
  rw [← integral_C B T, ← integral_X B T]
  exact (Commute.all _ _).map (integralEval B T)

lemma ordinary_commutes (a : Field2) : Commute (ordinary B a) (liftEnd S T) := by
  have hr : ScalarFractions.Represents (integral B) a (ordinary B a) := by
    intro x y _ e
    rw [← ordinary_base,← map_mul,e,ordinary_base]
  exact ScalarFractions.commutes (integral_unit B) hr (fun b => (integral_commutes B T b).eq)

def fieldEval : Field2[X] →+* AddMonoid.End (Space S) :=
  eval₂RingHom' (ordinary B) (liftEnd S T) (ordinary_commutes B T)

lemma field_C (a : Field2) : fieldEval B T (C a) = ordinary B a := eval₂_C _ _

lemma field_X : fieldEval B T X = liftEnd S T := eval₂_X _ _

lemma field_base (p : Int2[X]) :
    fieldEval B T (p.map (algebraMap Int2 Field2)) = integralEval B T p := by
  have h : (fieldEval B T).comp (mapRingHom (algebraMap Int2 Field2)) = integralEval B T := by
    apply Polynomial.ringHom_ext
    · intro a
      change fieldEval B T ((C a).map _) = _
      rw [map_C, field_C, ordinary_base, integral_C]
    change fieldEval B T (X.map _) = _
    rw [map_X,field_X,integral_X]
  exact DFunLike.congr_fun h p

def Regular : Prop := ∀ p : Int2[X], p ≠ 0 →
  Tendsto (fun n => size (S.V n) (finiteEval B T p n).ker) (along S) (𝓝 0)

lemma integral_bij (h : Regular B T) (p : Int2[X]) (hp : p ≠ 0) :
    Bijective (integralEval B T p) := liftEnd_bijective S _ (h p hp)

#print axioms finite_eq
#print axioms ordinary_commutes
#print axioms field_base
#print axioms integral_bij

end Graviterra.Shear.DyadicLift
end

end ShearDyadicEval
