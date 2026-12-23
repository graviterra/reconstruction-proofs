module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part03
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part09
public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part12
public import TetraStereo.Gaussian.Part17
public import TetraStereo.Gaussian.Part18
public import TetraStereo.Gaussian.Part19

@[expose] public section

section ScalarSingleOrbit

/-!
# Graviterra — matching score profiles give actual old-preserving similarity

This implication holds for every pair of arithmetic endomorphisms.
The same map realizes the canonical isometry of completed diagrams.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Hat Gaussian ScalarTerms ScalarTable

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S}

theorem same_old_orbit (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y))
    (a : Agrees (ranked S) D X Y) : Gaussian.SameOldOrbit D X Y := by
  have h : Match (ambient S) D X Y := ⟨hd,hx,hy,a⟩
  obtain ⟨g,hg,impl⟩ := exists_motion hd l hx hy a
  exact ⟨g,hg.maps,fun {_} [_] {_} hp => impl.fixed h hp⟩

#print axioms same_old_orbit

end Graviterra.ScalarSingle
end

end ScalarSingleOrbit

section ScalarSingleUnary

/-!
# Graviterra — one output coordinate suffices

All finite systems of response equations are allowed, but only the rank
of a single selected coordinate must be compared. To add one output,
rank-nullity uses that unary test after pinning every earlier output to
zero. The pinned domain is still old, even with repeated input or output
addresses.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarTerms ScalarTable ScalarWitness

section
open ScalarMeets
variable {V I J K L : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V}

def Unary (S : Space V κ) (D : Old V) (X Y : V →+ V) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : I),
      score S P i o (fun _ : Unit => k) X = score S P i o (fun _ : Unit => k) Y

def pinned (P : Set (I → V)) (k : Option K → I) : Set (I → V) :=
  P ∩ {v | v ∘ (k ∘ some) ∈ ({0} : Set (K → V))}

theorem pin [Fintype I] [Fintype K] {P : Set (I → V)} (hp : D.has P)
    (k : Option K → I) : D.has (pinned P k) :=
  D.cap hp (D.pull (k ∘ some) (bot_has D))

variable (P : Set (I → V)) (i o : J → I) (k : Option K → I) (Z : V →+ V)

lemma response_reindex (r : K → I) (e : K ≃ L) :
    {u : L → V | u ∘ e ∈ response P i o r Z} = response P i o (r ∘ e.symm) Z := by
  ext u
  constructor
  · rintro ⟨v,hv,eq⟩
    exact ⟨v,hv,funext fun j => (congrFun eq (e.symm j)).trans
      (congrArg u (e.apply_symm_apply j))⟩
  rintro ⟨v,hv,eq⟩
  exact ⟨v,hv,funext fun j => (congrArg (v ∘ r) (e.symm_apply_apply j)).symm.trans
    (congrFun eq (e j))⟩

lemma response_drop :
    ScalarSyntax.drop (response P i o k Z) = response P i o (k ∘ some) Z := by
  ext u
  constructor
  · rintro ⟨_,v,hv,e⟩
    exact ⟨v,hv,funext fun j => congrFun e (some j)⟩
  rintro ⟨v,hv,e⟩
  refine ⟨v (k none),v,hv,?_⟩
  funext j
  cases j with
  | none => rfl
  | some j => exact congrFun e j

lemma response_fibre :
    vert (response P i o k Z) =
      read (response (pinned P k) i o (fun _ : Unit => k none) Z) := by
  ext x
  constructor
  · rintro ⟨v,⟨hv,h⟩,e⟩
    exact ⟨v,⟨⟨hv,funext fun j => congrFun e (some j)⟩,h⟩,
      funext fun _ => congrFun e none⟩
  rintro ⟨v,⟨⟨hv,e⟩,h⟩,eq⟩
  refine ⟨v,⟨hv,h⟩,?_⟩
  funext j
  cases j with
  | none => exact congrFun eq ()
  | some j => exact congrFun (show v ∘ (k ∘ some) = 0 from e) j

variable [Fintype I] [Fintype J] [Fintype K]

theorem option_score (T : Ranks H) (hp : H.alg.has P)
    (hz : H.alg.has (ScalarTerms.graph Z)) :
    score S P i o k Z =
      score S P i o (k ∘ some) Z + score S (pinned P k) i o (fun _ : Unit => k none) Z := by
  unfold score
  rw [option_rank T (ScalarJoint.response_in hp hz i o k),response_drop,response_fibre,
    ← T.one (ScalarJoint.response_in (pin hp k) hz i o (fun _ : Unit => k none))]

def UnaryError (S : Space V κ) (D : Old V) (X Y : V →+ V) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : I),
      |score S P i o (fun _ : Unit => k) X - score S P i o (fun _ : Unit => k) Y| ≤ δ

theorem unary_error_zero : UnaryError S D X Y 0 ↔ Unary S D X Y := by
  simp only [UnaryError,Unary,abs_nonpos_iff,sub_eq_zero]

theorem arity_error (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    {δ : ℝ} (a : UnaryError S D X Y δ) {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    {R : Set (A → V)} (hr : D.has R) (f g : B → A) :
    ∀ q : W → A, |score S R f g q X - score S R f g q Y| ≤ (Fintype.card W : ℝ) * δ := by
  revert R
  refine Fintype.induction_empty_option (P := fun W [_] =>
    ∀ {R : Set (A → V)}, D.has R → ∀ q : W → A,
      |score S R f g q X - score S R f g q Y| ≤ (Fintype.card W : ℝ) * δ)
    ?_ ?_ ?_ W
  · intro L M _ e ih R hr q
    let _ := Fintype.ofEquiv M e.symm
    unfold score
    rw [reindex_rank T (ScalarJoint.response_in (hd hr) hx f g q) e.symm,
      reindex_rank T (ScalarJoint.response_in (hd hr) hy f g q) e.symm,
      response_reindex,response_reindex,← Fintype.card_congr e]
    exact ih hr (q ∘ e)
  · intro R hr q
    have z (Z : V →+ V) (hz : H.alg.has (ScalarTerms.graph Z)) :
        response R f g q Z = {0} := by
      ext v
      have e : v = 0 := funext fun j => j.elim
      rw [e]
      exact iff_of_true (H.zero (ScalarJoint.response_in (hd hr) hz f g q)) rfl
    unfold score
    rw [z X hx,z Y hy]
    simp
  intro L _ ih R hr q
  rw [option_score R f g q X T (hd hr) hx,option_score R f g q Y T (hd hr) hy,
    add_sub_add_comm,Fintype.card_option,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (ih hr (q ∘ some)) (a (pin hr q) f g (q none)))

theorem agrees_iff_unary (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y)) :
    Agrees S D X Y ↔ Unary S D X Y := by
  constructor
  · exact fun a {_ _} [_] [_] {_} hp i o k => a hp i o (fun _ : Unit => k)
  intro a A B W _ _ _ R hr f g q
  simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using
    arity_error T hd hx hy (unary_error_zero.mpr a) hr f g q

end

open Hat
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S}

theorem unary_iff_motion (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    Unary (ranked S) D X Y ↔ ∃ g, Motion D X Y g :=
  (agrees_iff_unary (ranks S) hd hx hy).symm.trans (agrees_iff_motion hd l hx hy)

#print axioms response_fibre
#print axioms option_score
#print axioms arity_error
#print axioms agrees_iff_unary
#print axioms unary_iff_motion

end Graviterra.ScalarSingle
end

end ScalarSingleUnary

section ScalarImplications

/-!
# Graviterra — one-way implications suffice for the entire vector orbit

Compare an action X avoiding old quotient coincidences to an arbitrary
arithmetic operator Y. Every universal implication used here has just
two old predicates and one block of equations. Testing implication only
from X to Y suffices for full equivalence, with a completed isometry.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Function Set Hat Gaussian ScalarTable ScalarTerms
variable {S : Hat.System} {D : Old (Space S)} {X Y : Space S →+ Space S}

def Includes (D : Old (Space S)) (X Y : Space S →+ Space S) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Set (I → Space S)} {Z : Set (K → Space S)}, D.has P → D.has Z →
    ∀ (i o : J → I) (k : K → I),
    (∀ v ∈ P, select o v = X ∘ select i v → select k v ∈ Z) →
    ∀ v ∈ P, select o v = Y ∘ select i v → select k v ∈ Z

theorem Embeds.includes (e : Embeds D Y X) : Includes D X Y := by
  obtain ⟨g,eq,fix⟩ := e
  intro I J K _ _ _ P Z hp hz i o k h v hv hy
  apply (fix hz _).mpr
  apply h (g ∘ v) ((fix hp v).mp hv)
  exact funext fun j => (congrArg g (congrFun hy j)).trans (eq _)

theorem Includes.keep (incl : Includes D X Y) (hx : Preserves D X) : Preserves D Y := by
  intro I _ P hp v hv
  have hi := D.pull (Sum.inl : I → I ⊕ I) hp
  refine incl hi hp Sum.inl Sum.inr Sum.inr ?_ (Sum.elim v (Y ∘ v)) hv rfl
  intro w hw e
  rw [e]
  exact hx hp (select Sum.inl w) hw

theorem Includes.avoids (incl : Includes D X Y) (hx : Avoids D X) : Avoids D Y :=
  fun {_ _} [_] [_] {_ _} hp hz i o h => incl hp hz i o i (hx hp hz i o h)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (a : Admissible D X)
  (hy : (ambient S).alg.has (ScalarTerms.graph Y))

include hd l cl a hy

theorem same_iff_admissible : SameOldOrbit D X Y ↔ Admissible D Y := by
  constructor
  · intro e
    obtain ⟨g,hg,fix⟩ := e.symm
    exact a.of_embedding hy ⟨g,hg,fix⟩
  exact fun b => ScalarSingle.same_old_orbit hd l a.graph hy (agrees hd cl a b)

theorem same_iff_embedding : SameOldOrbit D X Y ↔ Embeds D Y X := by
  constructor
  · intro e
    obtain ⟨g,hg,fix⟩ := e.symm
    exact ⟨g,hg,fix⟩
  exact fun e => (same_iff_admissible hd l cl a hy).mpr (a.of_embedding hy e)

theorem same_iff_includes : SameOldOrbit D X Y ↔ Includes D X Y := by
  refine ⟨fun e => ((same_iff_embedding hd l cl a hy).mp e).includes,?_⟩
  intro i
  exact (same_iff_admissible hd l cl a hy).mpr ⟨hy,i.keep a.keep,i.avoids a.avoids⟩

theorem same_iff_scores : SameOldOrbit D X Y ↔ Agrees (ranked S) D X Y :=
  ⟨fun e => agrees hd cl a ((same_iff_admissible hd l cl a hy).mp e),
    ScalarSingle.same_old_orbit hd l a.graph hy⟩

theorem same_iff_unary : SameOldOrbit D X Y ↔ ScalarSingle.Unary (ranked S) D X Y :=
  (same_iff_scores hd l cl a hy).trans (ScalarSingle.agrees_iff_unary (ranks S) hd a.graph hy)

theorem same_iff_isometry : SameOldOrbit D X Y ↔ ∃ g, ScalarSingle.Motion D X Y g :=
  (same_iff_scores hd l cl a hy).trans (ScalarSingle.agrees_iff_motion hd l a.graph hy)

#print axioms Embeds.includes
#print axioms Includes.keep
#print axioms Includes.avoids
#print axioms same_iff_admissible
#print axioms same_iff_embedding
#print axioms same_iff_includes
#print axioms same_iff_scores
#print axioms same_iff_unary
#print axioms same_iff_isometry

end Graviterra.ScalarChain
end

end ScalarImplications

section ScalarSingleCountable

/-!
# Graviterra — countably many real numbers classify the marked diagram

For a separable old diagram the same countable list works for all
arithmetic operators. Each number is a one-output score. An error at
most δ on the list gives error at most kδ on every k-output test.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Set Function ScalarTerms ScalarTable

section
open ScalarMeets
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} {n : ℕ}

def encode (P : Set (I → V)) (i o : J → I) (k : I) (e : J ≃ Fin n) :=
  {z : Sorts Unit n → V | ∃ v ∈ P, z (.inl ()) = v k ∧ ∀ j,
    z (.inr (none,e j)) = v (i j) ∧ z (.inr (some false,e j)) = v (o j)}

theorem encode_old [Fintype I] [Fintype J] {P : Set (I → V)} (hp : D.has P)
    (i o : J → I) (k : I) (e : J ≃ Fin n) : D.has (encode P i o k e) := by
  let r (a : Sorts Unit n) (b : I) : Bool → Sorts Unit n ⊕ I :=
    fun s => if s then .inr b else .inl a
  have h (a b) : D.has {w : Sorts Unit n ⊕ I → V | w (.inl a) = w (.inr b)} :=
    D.pull (r a b) D.diag
  exact D.project (I := Sorts Unit n) (J := I) (D.cap (D.pull Sum.inr hp)
    (D.cap (h (.inl ()) k) (D.all _ fun j => D.cap
      (h (.inr (none,e j)) (i j)) (h (.inr (some false,e j)) (o j)))))

theorem encoded (P : Set (I → V)) (i o : J → I) (k : I) (e : J ≃ Fin n) (Z : V →+ V) :
    see Z Z (encode P i o k e) = response P i o (fun _ : Unit => k) Z := by
  ext u
  constructor
  · rintro ⟨w,v,hv,a,b⟩
    have same (j : J) : w (e j) = v (i j) := (b j).1
    refine ⟨v,⟨hv,(res_zero ..).mpr ?_⟩,funext fun _ => Eq.symm a⟩
    exact fun j => (show Z (w (e j)) = v (o j) from (b j).2).symm.trans
      (congrArg Z (same j))
  rintro ⟨v,⟨hv,b⟩,rfl⟩
  refine ⟨v ∘ i ∘ e.symm,v,hv,rfl,?_⟩
  intro j
  have eq : (v ∘ i ∘ e.symm) (e j) = v (i j) :=
    congrArg (v ∘ i) (e.symm_apply_apply j)
  exact ⟨eq,(congrArg Z eq).trans ((res_zero ..).mp b j).symm⟩

theorem dense_error (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (p : ℕ → Set (Sorts Unit n → V)) (hp : ∀ j, D.has (p j))
    {P : Set (Sorts Unit n → V)} (old : D.has P)
    (near : ∀ ε : ℝ, 0 < ε → ∃ j, ScalarTable.dist S P (p j) < ε)
    {δ : ℝ} (err : ∀ j, |value S (p j) X X - value S (p j) Y Y| ≤ δ) :
    |value S P X X - value S P Y Y| ≤ δ := by
  by_contra! big
  obtain ⟨j,d⟩ := near _ (half_pos (sub_pos.mpr big))
  have x := (lipschitz T hx hx (hd old) (hd (hp j))).trans_lt d
  have y := (lipschitz T hy hy (hd old) (hd (hp j))).trans_lt d
  rw [abs_sub_comm] at y
  have b := (abs_sub_le (value S P X X) (value S (p j) X X) (value S P Y Y)).trans
    (add_le_add le_rfl (abs_sub_le _ (value S (p j) Y Y) _))
  linarith only [b,x,y,err j]

theorem countable_tests (T : Ranks H) (hd : InAmbient H D) (dense : ScalarTable.Dense S D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → V), (∀ n j, D.has (p n j)) ∧
      ∀ (X Y : V →+ V), H.alg.has (ScalarTerms.graph X) → H.alg.has (ScalarTerms.graph Y) →
        ∀ δ : ℝ, (∀ n j, |value S (p n j) X X - value S (p n j) Y Y| ≤ δ) ↔
          UnaryError S D X Y δ := by
  choose p old near using dense
  refine ⟨p,old,?_⟩
  intro X Y hx hy δ
  constructor
  · intro err A B _ _ P hp i o k
    let e := Fintype.equivFin B
    have he := encode_old hp i o k e
    have d := dense_error T hd hx hy _ (old _) he (near _ _ he) (err _)
    unfold value at d
    rw [← T.one (H.alg.observe (hd he) hx hx),← T.one (H.alg.observe (hd he) hy hy),
      encoded,encoded] at d
    exact d
  intro err n j
  unfold value
  rw [← T.one (H.alg.observe (hd (old n j)) hx hx),← T.one (H.alg.observe (hd (old n j)) hy hy),
    ← response_eq,← response_eq]
  exact err (old n j) input output (.inl ())

end

open Hat
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}

theorem classification (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (dense : ScalarTable.Dense (ranked S) D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → Space S), (∀ n j, D.has (p n j)) ∧
      ∀ (X Y : Space S →+ Space S),
        (ambient S).alg.has (ScalarTerms.graph X) → (ambient S).alg.has (ScalarTerms.graph Y) →
        ((∀ n j, value (ranked S) (p n j) X X = value (ranked S) (p n j) Y Y) ↔
          ∃ g, Motion D X Y g) := by
  obtain ⟨p,hp,r⟩ := countable_tests (ranks S) hd dense
  refine ⟨p,hp,?_⟩
  intro X Y hx hy
  rw [← unary_iff_motion hd l hx hy,← unary_error_zero,← r X Y hx hy]
  simp only [abs_nonpos_iff,sub_eq_zero]

#print axioms encode_old
#print axioms encoded
#print axioms dense_error
#print axioms countable_tests
#print axioms classification

end Graviterra.ScalarSingle
end

end ScalarSingleCountable

section ScalarSingleDistance

/-!
# Graviterra — a sharp rank-distance bound per use of the graph

A response with m operator equations changes rank by at most m times
the normalized rank of the difference. This holds for every arithmetic
domain, regardless of its number of output coordinates. If the first
graph itself can be tested, a single equation attains the bound.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarWitness
variable {V I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {X Y : V →+ V}

private def block (U : Set (Unit → V)) (J : Type) : Set (J → V) :=
  {v | ∀ j, (fun _ : Unit => v j) ∈ U}

private theorem block_has {U : Set (Unit → V)} (hu : H.alg.has U) (J : Type) [Fintype J] :
    H.alg.has (block U J) :=
  H.alg.all _ fun j : J => H.alg.pull (fun _ : Unit => j) hu

variable (T : Ranks H)
include T

private theorem block_rank {U : Set (Unit → V)} (hu : H.alg.has U) (J : Type) [Fintype J] :
    S.G.d (block U J) = (Fintype.card J : ℝ) * S.G.d U := by
  refine Fintype.induction_empty_option (P := fun J [_] =>
    S.G.d (block U J) = (Fintype.card J : ℝ) * S.G.d U) ?_ ?_ ?_ J
  · intro A B _ e ih
    let _ := Fintype.ofEquiv B e.symm
    have eq : {v : A → V | v ∘ e.symm ∈ block U B} = block U A := by
      ext v
      exact ⟨fun h j => by simpa using h (e j), fun h j => h (e.symm j)⟩
    rw [reindex_rank T (block_has hu B) e.symm,eq,← Fintype.card_congr e]
    exact ih
  · have eq : block U PEmpty = {0} := by
      ext v
      exact iff_of_true (fun j => j.elim) (funext fun j => j.elim)
    change S.G.d (block U PEmpty) = (Fintype.card PEmpty.{1} : ℝ) * S.G.d U
    rw [eq,T.empty]
    simp
  intro A _ ih
  have drop : ScalarSyntax.drop (block U (Option A)) = block U A := by
    ext v
    constructor
    · rintro ⟨a,h⟩ j
      exact h (some j)
    intro h
    refine ⟨0,?_⟩
    rintro (_|j)
    · exact H.zero hu
    exact h j
  have fibre : vert (block U (Option A)) = read U := by
    ext v
    refine ⟨fun h => h none,?_⟩
    rintro h (_|j)
    · exact h
    exact H.zero hu
  rw [option_rank T (block_has hu _),drop,fibre,ih,← T.one hu,Fintype.card_option,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem difference_rank (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) :
    S.G.d (slope Y '' ScalarTerms.graph X) =
      ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2 := by
  have hs : H.alg.has (plot (slope Y)) :=
    minus_has T (select_has H.alg (fun _ : Unit => true)) (map_has hy (fun _ => false))
  have e := nullity T hs hx
  rw [graph_rank T hx,slope_agreement] at e
  unfold ScalarTable.dist
  rw [graph_rank T hx,graph_rank T hy]
  linarith only [e]

variable [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}

private theorem loss (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) (hp : H.alg.has P)
    (i o : J → I) (k : K → I) :
    score S P i o k X - score S P i o k Y ≤
      Fintype.card J * (ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2) := by
  let A := part (residual i o X) P
  let B := part (residual i o Y) P
  let R := part (residual i o Y) A
  let W := slope Y '' ScalarTerms.graph X
  have ry : H.alg.has (plot (residual i o Y)) := minus_has T (select_has H.alg o) (map_has hy i)
  have ha : H.alg.has A := part_has (minus_has T (select_has H.alg o) (map_has hx i)) hp
  have hb : H.alg.has B := part_has ry hp
  have hr : H.alg.has R := part_has ry ha
  have hw : H.alg.has W := image_has
    (minus_has T (select_has H.alg (fun _ : Unit => true)) (map_has hy (fun _ => false))) hx
  have sub : residual i o Y '' A ⊆ block W J := by
    rintro _ ⟨v,hv,rfl⟩ j
    exact ⟨ScalarLift.pair (v (i j)) (v (o j)),((res_zero ..).mp hv.2 j).symm,rfl⟩
  have cost := ScalarTable.mono T (image_has ry ha) (block_has hw J) sub
  rw [block_rank T hw] at cost
  have hk := select_has H.alg k
  have e₁ := nullity T hk ha
  have e₂ := nullity T hk hr
  have e₃ := nullity T ry ha
  have d := ScalarTable.mono T (part_has hk hr) (part_has hk ha) (fun _ hu => ⟨hu.1.1,hu.2⟩)
  have bound := ScalarTable.mono T (image_has hk hr) (image_has hk hb)
    (Set.image_mono (fun _ hu => ⟨hu.1.1,hu.2⟩ : R ⊆ B))
  rw [← difference_rank T hx hy]
  change S.G.d (select k '' A) - S.G.d (select k '' B) ≤ Fintype.card J * S.G.d W
  change S.G.d A = S.G.d (residual i o Y '' A) + S.G.d R at e₃
  linarith only [cost,e₁,e₂,e₃,d,bound]

theorem equation_error (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) (hp : H.alg.has P)
    (i o : J → I) (k : K → I) :
    |score S P i o k X - score S P i o k Y| ≤
      Fintype.card J * (ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2) := by
  refine abs_sub_le_iff.mpr ⟨loss T hx hy hp i o k,?_⟩
  rw [dist_symm]
  exact loss T hy hx hp i o k

theorem coincidence (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) :
    score S (ScalarTerms.graph X) (fun _ : Unit => false) (fun _ => true) (fun _ : Unit => false) Y =
      S.G.d (ScalarTerms.graph X ∩ ScalarTerms.graph Y) := by
  change S.G.d (first V '' part (slope Y) (ScalarTerms.graph X)) = _
  rw [slope_agreement]
  symm
  apply select_rank T (H.alg.cap hx hy) (fun _ : Unit => false)
  intro v hv h
  have a : v false = 0 := congrFun h ()
  exact funext fun b => by
    cases b
    · exact a
    exact graph_vertical hx v hv.1 a

theorem attained (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) :
    score S (ScalarTerms.graph X) (fun _ : Unit => false) (fun _ => true) (fun _ : Unit => false) X -
      score S (ScalarTerms.graph X) (fun _ : Unit => false) (fun _ => true) (fun _ : Unit => false) Y =
      ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2 := by
  rw [coincidence T hx hx,coincidence T hx hy,inter_self]
  unfold ScalarTable.dist
  rw [graph_rank T hx,graph_rank T hy]
  linarith only

#print axioms difference_rank
#print axioms equation_error
#print axioms coincidence
#print axioms attained

end Graviterra.ScalarSingle
end

end ScalarSingleDistance

section ScalarSingleCalibration

/-!
# Graviterra — sensitivity of one-operator observations

A countable list of scalar observations gives an exact test for every
uniform tolerance. Two different quantities control the error. Each
output coordinate costs at most the list tolerance. Each use of the
unknown operator costs at most the normalized rank of the difference.
If one graph was already observable, a single output and a single use
recover that normalized rank.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable
variable {V : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V}

def Tolerance (S : Space V κ) (D : Old V) (X Y : V →+ V) (δ : ℝ) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : K → I), |score S P i o k X - score S P i o k Y| ≤
      min (Fintype.card K * δ)
        (Fintype.card J * (ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2))

theorem calibrated (T : Ranks H) (hd : InAmbient H D) (dense : ScalarTable.Dense S D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → V), (∀ n j, D.has (p n j)) ∧
      ∀ (X Y : V →+ V), H.alg.has (ScalarTerms.graph X) → H.alg.has (ScalarTerms.graph Y) →
        ∀ δ : ℝ, (∀ n j, |value S (p n j) X X - value S (p n j) Y Y| ≤ δ) ↔
          Tolerance S D X Y δ := by
  obtain ⟨p,hp,r⟩ := countable_tests T hd dense
  refine ⟨p,hp,?_⟩
  intro X Y hx hy δ
  rw [r X Y hx hy δ]
  constructor
  · intro a I J K _ _ _ P hp i o k
    exact le_min (arity_error T hd hx hy a hp i o k) (equation_error T hx hy (hd hp) i o k)
  intro a I J _ _ P hp i o k
  have b := (a hp i o (fun _ : Unit => k)).trans (min_le_left _ _)
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul] using b

theorem visible_bound (T : Ranks H) (hd : InAmbient H D) (hx : D.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) {δ : ℝ} (a : UnaryError S D X Y δ) :
    ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2 ≤ δ := by
  have b := a hx (fun _ : Unit => false) (fun _ => true) false
  rw [attained T (hd hx) hy] at b
  exact (le_abs_self _).trans b

theorem visible_iff (T : Ranks H) (hd : InAmbient H D) (hx : D.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) : Agrees S D X Y ↔ X = Y := by
  constructor
  · intro a
    have bound := visible_bound T hd hx hy
      (unary_error_zero.mpr ((agrees_iff_unary T hd (hd hx) hy).mp a))
    have e := dist_zero T (hd hx) hy (by linarith only [bound])
    apply AddMonoidHom.ext
    intro x
    have g : ScalarLift.pair x (X x) ∈ ScalarTerms.graph Y := e.subset rfl
    exact Eq.symm g
  rintro rfl
  exact Agrees.refl _ _ _

#print axioms calibrated
#print axioms visible_bound
#print axioms visible_iff

end Graviterra.ScalarSingle
end

end ScalarSingleCalibration

section ScalarAllOperators

/-!
# Graviterra — the whole arithmetic orbit of the shear on Gaussian vectors

For an arbitrary arithmetic candidate, a single list of unary score
comparisons characterizes membership in the vector orbit of the shear.
The same orbit can be recognized using one-way implications, embeddings
or unbounded lengths of power columns together with old preservation.
A joint swap is not asserted for a general candidate.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X U : Space S →+ Space S}

structure OrbitTests (D : Old (Space S)) (U X : Space S →+ Space S) : Prop where
  logical : SameOldOrbit D U X ↔ Includes D U X
  vectors : SameOldOrbit D U X ↔ Embeds D X U
  quotient : SameOldOrbit D U X ↔ Preserves D X ∧ Avoids D X
  comparison : SameOldOrbit D U X ↔ Preserves D X ∧ Vertical D X
  unbounded : SameOldOrbit D U X ↔ Preserves D X ∧ ∀ N, ∃ n ≥ N, Density D X n
  columns : SameOldOrbit D U X ↔ Preserves D X ∧ ∀ n, Density D X n
  scores : SameOldOrbit D U X ↔ Agrees (ranked S) D U X
  unary : SameOldOrbit D U X ↔ ScalarSingle.Unary (ranked S) D U X
  isometry : SameOldOrbit D U X ↔ ∃ g, ScalarSingle.Motion D U X g

theorem orbit_tests (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : OrbitTests D U X := by
  have a : SameOldOrbit D U X ↔ Preserves D X ∧ Avoids D X :=
    (same_iff_admissible hd l cl hu hx).trans
      ⟨fun h => ⟨h.keep,h.avoids⟩,fun h => ⟨hx,h.1,h.2⟩⟩
  exact ⟨same_iff_includes hd l cl hu hx,same_iff_embedding hd l cl hu hx,a,
    a.trans (and_congr_right (fun keep => (vertical_iff hd cl l hx keep).symm)),
    a.trans (and_congr_right (fun keep => (unbounded_iff hd cl l hx keep).symm)),
    a.trans (and_congr_right (fun keep => (all_iff hd cl l hx keep).symm)),
    same_iff_scores hd l cl hu hx,same_iff_unary hd l cl hu hx,
    same_iff_isometry hd l cl hu hx⟩

theorem catalogue (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
    (dense : ScalarTable.Dense (ranked S) D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → Space S), (∀ n j, D.has (p n j)) ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) →
        OrbitTests D U X ∧ (SameOldOrbit D U X ↔ ∀ n j,
          value (ranked S) (p n j) U U = value (ranked S) (p n j) X X) := by
  obtain ⟨p,hp,f⟩ := ScalarSingle.classification hd l dense
  refine ⟨p,hp,?_⟩
  intro X hx
  have a := orbit_tests hd l cl hu hx
  exact ⟨a,a.isometry.trans (f U X hu.graph hx).symm⟩
end

namespace Seven

theorem arithmetic_orbit (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) :
    letI := scalars Γ u hu
    let D := observed Γ u hu
    let S := model Γ u hu
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → W u hu), (∀ n j, D.has (p n j)) ∧
      ∀ X : W u hu →+ W u hu, (ambient S).alg.has (ScalarTerms.graph X) →
        OrbitTests D (U u hu) X ∧ (SameOldOrbit D (U u hu) X ↔ ∀ n j,
          value (ranked S) (p n j) (U u hu) (U u hu) = value (ranked S) (p n j) X X) := by
  let _ := scalars Γ u hu
  have h := contains_observed Γ u hu
  refine catalogue (experiment Γ u hu).old h.linear h.rankClosed ?_
    (ScalarGenerated.dense (data u hu (codes Γ)))
  simpa only [Cubic.orbit,pow_zero,pow_one] using admissible (experiment Γ u hu) h.linear

#print axioms orbit_tests
#print axioms catalogue
#print axioms arithmetic_orbit

end Seven
end Graviterra.Gaussian
end

end ScalarAllOperators

section ShearDyadicResidual

/-!
# Graviterra — the infinite-orbit test in arbitrary arity

A system of equations selecting one tuple from another has no solutions
in a stable arithmetic relation if its input determines all coordinates
and the equation varies over an infinite orbit. Adding the input test
as a comparison at infinity makes the baseline exactly zero.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms

variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  {P : Set (I → V)} [Fintype I] [Fintype J]

private theorem sum_bound (T : Ranks H) (F : Family H U)
    (hp : H.alg.has P) (st : Stable U P) (i o : J → I)
    (v : part (select i) P = {0}) (s : Finset ℕ) :
    (∑ a ∈ s, S.G.d (part (residual i o (U a)) P)) ≤ (Fintype.card J : ℝ) := by
  let R : Option ℕ → (I → V) →+ (J → V) :=
    fun a => a.elim (select i) (fun j => residual i o (U j))
  have t := separated T F i o hp st
  have r : Residual H P R (select i) := by
    refine ⟨hp,?_,t.head,?_⟩
    · rintro (_|a)
      · exact t.head
      exact t.eqns a
    rintro (_|a) (_|b) h
    · exact (h rfl).elim
    · change residual i o (U b) '' part (select i) P = select i '' part (select i) P
      rw [v,zero_map,zero_map]
    · rfl
    exact t.cross a b (fun e => h (congrArg some e))
  have h := charge_sum T r (s.image some) none
  rw [Finset.sum_image (Option.some_injective ℕ).injOn] at h
  change (∑ a ∈ s, (S.G.d (part (residual i o (U a)) P) - S.G.d (part (select i) P))) ≤
    (Fintype.card J : ℝ) at h
  simpa only [v,T.empty,sub_zero] using h

private theorem move (T : Ranks H) {L : V ≃+ V} (hl : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (hs : ∀ u ∈ P, L ∘ u ∈ P)
    {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (e : ∀ x, L (X x) = Y (L x)) (i o : J → I) :
    S.G.d (part (residual i o Y) P) = S.G.d (part (residual i o X) P) := by
  have he : act L.toAddMonoidHom I '' part (residual i o X) P =
      part (residual i o Y) P := by
    apply Subset.antisymm
    · rintro _ ⟨u,⟨hu,h⟩,rfl⟩
      refine ⟨hs u hu,(res_zero ..).mpr ?_⟩
      exact fun j => (congrArg L ((res_zero ..).mp h j)).trans (e _)
    rintro w ⟨hw,hg⟩
    obtain ⟨u,hu,rfl⟩ := (stabilized T hl hp hs).symm.subset hw
    refine ⟨u,⟨hu,(res_zero ..).mpr ?_⟩,rfl⟩
    exact fun j => L.injective (((res_zero ..).mp hg j).trans (e _).symm)
  rw [← he]
  exact rank_act T hl (part_has (minus_has T (select_has H.alg o) (map_has hx i)) hp)

theorem free (M : Setup H D C q U) (hp : H.alg.has P)
    (keep : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
      ∀ u ∈ P, Z ∘ u ∈ P)
    (i o : J → I) (v : part (select i) P = {0}) :
    part (residual i o (U 0)) P = {0} := by
  have F : Family H U := ⟨fun n => M.joint.has (.inr n),
    fun n m => M.joint.commute (.inr n) (.inr m),
    fun n m h => M.joint.sep (.inr n) (.inr m) (Sum.inr_injective.ne h)⟩
  have st : Stable U P := fun n => keep _ (F.has n) (M.keepU n)
  have same (n : ℕ) : S.G.d (part (residual i o (U n)) P) =
      S.G.d (part (residual i o (U 0)) P) := by
    obtain ⟨L,hl,ho,e,_⟩ := M.orbit n
    exact move M.ranks hl hp (keep L.toAddMonoidHom hl ho) (F.has 0) e i o
  by_contra ne
  have pos := M.ranks.strict (bot_has H.alg) (part_has (res_has M.ranks F i o 0) hp)
    (singleton_subset_iff.mpr ⟨H.zero hp,(residual i o (U 0)).map_zero⟩) (Ne.symm ne)
  rw [M.ranks.empty] at pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card J : ℝ) / S.G.d (part (residual i o (U 0)) P))
  have b := sum_bound M.ranks F hp st i o v (Finset.range n)
  simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  exact (not_lt_of_ge b) ((div_lt_iff₀ pos).mp hn)

#print axioms free

end Graviterra.Shear.OrbitTest
end

end ShearDyadicResidual

section ShearDyadicRows

/-!
# Graviterra — identifying arithmetic rows of operator coefficients

Finite sums and compositions use only labelled graphs and addition.
No rational module structure or scalar field for the coefficients is needed.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Set Function ScalarMeets ScalarTerms ScalarTable

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
    {H : Ambient S} {D : Old V}

theorem graph_mul {X Y : AddMonoid.End V} (hx : D.has (ScalarTerms.graph X))
    (hy : D.has (ScalarTerms.graph Y)) : D.has (ScalarTerms.graph (X * Y)) := by
  have h := D.drop (D.cap (D.pull (fun b : Bool => if b then none else some false) hy)
    (D.pull (fun b : Bool => if b then some true else none) hx))
  convert h using 1
  ext u
  change X (Y (u false)) = u true ↔ ∃ v, Y (u false) = v ∧ X v = u true
  simp

theorem graph_pow {X : AddMonoid.End V} (hx : D.has (ScalarTerms.graph X)) (n : ℕ) :
    D.has (ScalarTerms.graph (X ^ n : AddMonoid.End V)) := by
  induction n with
  | zero => rw [pow_zero]; exact D.diag
  | succ n ih => rw [pow_succ]; exact graph_mul ih hx

lemma sum_eval {W : Type} [AddCommGroup W] (A : J → V →+ W) (s : Finset J) (v : V) :
    (∑ j ∈ s, A j) v = ∑ j ∈ s, A j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact congrArg (A j v + ·) ih

variable (T : Ranks H) [Fintype I] [Fintype J]

def row (C : J → AddMonoid.End V) (f : J → I) : (I → V) →+ (Unit → V) :=
  ∑ j, (act (C j) Unit).comp (select (fun _ => f j))

omit [Fintype I] in
lemma row_apply (C : J → AddMonoid.End V) (f : J → I) (u : I → V) :
    row C f u () = ∑ j, C j (u (f j)) := by
  simp only [row, sum_eval, Finset.sum_apply]
  rfl

include T in
lemma row_has [Nonempty I] {C : J → AddMonoid.End V} (h : ∀ j, H.alg.has (ScalarTerms.graph (C j)))
    (f : J → I) : H.alg.has (plot (row C f)) := by
  classical
  let l : Unit → I := fun _ => Classical.arbitrary I
  have z : H.alg.has (plot (0 : (I → V) →+ (Unit → V))) := by
    simpa only [sub_self] using minus_has T (select_has H.alg l) (select_has H.alg l)
  unfold row
  induction Finset.univ (α := J) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact z
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simpa only [zero_sub,sub_neg_eq_add] using
      minus_has T (map_has (h j) (fun _ : Unit => f j)) (minus_has T z ih)

include T in
theorem row_kernel [Nonempty I] {C : I → AddMonoid.End V}
    (h : ∀ i, H.alg.has (ScalarTerms.graph (C i))) :
    H.alg.has {v : I → V | (∑ i, C i (v i)) = 0} := by
  have a := part_has (row_has T h id) H.alg.full
  convert a using 1
  ext u
  change (∑ i, C i (u i)) = 0 ↔ u ∈ univ ∧ row C id u = 0
  constructor
  · intro e
    exact ⟨mem_univ _,funext fun _ => (row_apply C id u).trans e⟩
  exact fun e => (row_apply C id u).symm.trans (congrFun e.2 ())

include T in
theorem graph_sum {C : J → AddMonoid.End V} (h : ∀ j, H.alg.has (ScalarTerms.graph (C j))) :
    H.alg.has (ScalarTerms.graph (∑ j, C j : AddMonoid.End V)) := by
  let f : Unit ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have a := H.alg.pull f (row_has T h (fun _ => ()))
  convert a using 1
  ext u
  change (∑ j, C j) (u false) = u true ↔ (fun _ : Unit => u true) =
    row C (fun _ => ()) (fun _ => u false)
  erw [sum_eval]
  have eq := row_apply C (fun _ => ()) (fun _ => u false)
  exact ⟨fun h => funext fun _ => (eq.trans h).symm,
    fun h => eq.symm.trans (congrFun h ()).symm⟩

#print axioms graph_mul
#print axioms graph_pow
#print axioms row_kernel
#print axioms graph_sum

end Graviterra.Shear.OrbitTest
end

end ShearDyadicRows

section ShearDyadicCompanion

/-!
# Graviterra — a companion relation with operator coefficients

At any infinite orbit in a ranked arithmetic table, an operator polynomial
with observed or central coefficients and injective leading term is bijective.
No commutation between different coefficients is assumed. More generally
their graphs need only be arithmetic and invariant under the arithmetic
operators preserving the old observations.

The equation on d+1 vectors is the single row ∑ᵢ Aᵢvᵢ = 0. The input is its
first d coordinates, the output its last d. An orbit test forces the only
solution with vᵢ₊₁ = Uvᵢ to be the all-zero tuple.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTerms ScalarTable

variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  {d : ℕ}

structure Coefficient (H : Ambient S) (D : Old V) (A : AddMonoid.End V) : Prop where
  graph : H.alg.has (ScalarTerms.graph A)
  stable : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
    ∀ x, A (Z x) = Z (A x)

theorem admissible (inc : InAmbient H D) {A : AddMonoid.End V}
    (h : D.has (ScalarTerms.graph A) ∨ Central H A) : Coefficient H D A := by
  rcases h with h|h
  · exact ⟨inc h, fun _ _ keep x => keep h (ScalarLift.pair x (A x)) rfl⟩
  exact ⟨h.1,fun _ hz _ => h.2 _ hz⟩

variable (A : Fin (d+1) → AddMonoid.End V)

def equations := {v : Fin (d+1) → V | (∑ i, A i (v i)) = 0}

lemma unique (lead : Injective (A (Fin.last d))) :
    part (select (Fin.castSucc : Fin d → Fin (d+1))) (equations A) = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨?_,rfl⟩)
  · intro v hv
    have zero (i : Fin d) : v i.castSucc = 0 := congrFun hv.2 i
    have eq : (∑ i, A i (v i)) = 0 := hv.1
    rw [Fin.sum_univ_castSucc] at eq
    simp only [zero,_root_.map_zero,Finset.sum_const_zero,zero_add] at eq
    exact funext fun i => Fin.lastCases (lead (eq.trans (_root_.map_zero _).symm)) zero i
  change (∑ i, A i 0) = 0
  simp

def polynomial (X : AddMonoid.End V) : AddMonoid.End V := ∑ i, A i * X ^ i.val

theorem arithmetic (T : Ranks H) (h : ∀ i, H.alg.has (ScalarTerms.graph (A i)))
    {X : AddMonoid.End V} (hx : H.alg.has (ScalarTerms.graph X)) :
    H.alg.has (ScalarTerms.graph (polynomial A X)) :=
  graph_sum T (C := fun i => A i * X ^ i.val) (fun i => graph_mul (h i) (graph_pow hx _))

variable (M : Setup H D C q U) (h : ∀ i, Coefficient H D (A i))
  (lead : Injective (A (Fin.last d)))
include M h lead

theorem trivial {x : V} (hx : polynomial A (U 0) x = 0) : x = 0 := by
  have hp : H.alg.has (equations A) := row_kernel M.ranks (fun i => (h i).graph)
  have st : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
      ∀ v ∈ equations A, Z ∘ v ∈ equations A := by
    intro Z hz keep v hv
    change (∑ i, A i (Z (v i))) = 0
    change (∑ i, A i (v i)) = 0 at hv
    simp only [fun i => (h i).stable Z hz keep,← map_sum,hv,_root_.map_zero]
  have test := free M hp st Fin.castSucc Fin.succ (unique A lead)
  let X : AddMonoid.End V := U 0
  let v : Fin (d+1) → V := fun i => (X ^ i.val) x
  have inside : v ∈ equations A := by
    unfold polynomial at hx
    erw [sum_eval] at hx
    exact hx
  have shift : residual Fin.castSucc Fin.succ (U 0) v = 0 := by
    rw [res_zero]
    intro j
    change (X ^ (j.val+1)) x = X ((X ^ j.val) x)
    rw [pow_succ']
    rfl
  have e : v = 0 := test.subset ⟨inside,shift⟩
  have b := congrFun e 0
  change (X ^ 0) x = 0 at b
  rwa [pow_zero] at b

theorem invertible : Bijective (polynomial A (U 0)) := by
  have hx : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hp := arithmetic A M.ranks (fun i => (h i).graph) (X := U 0) hx
  have hz : H.alg.has (ScalarTerms.graph (0 : V →+ V)) :=
    H.alg.sub (fun b : Bool => if b then some true else none) H.alg.diag
  have he : ScalarTerms.graph (polynomial A (U 0)) ∩ ScalarTerms.graph (0 : V →+ V) = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨_root_.map_zero _,rfl⟩)
    rintro v ⟨a,b⟩
    have y : v true = 0 := Eq.symm b
    have x := trivial A M h lead ((show polynomial A (U 0) (v false) = v true from a).trans y)
    exact funext fun j => by cases j with | false => exact x | true => exact y
  have bij := (full_gap M.ranks hp (X := 0) hz he).invertible
  simpa only [AddMonoidHom.zero_apply,sub_zero] using bij

#print axioms admissible
#print axioms unique
#print axioms arithmetic
#print axioms trivial
#print axioms invertible

end Graviterra.Shear.OrbitTest
end

end ShearDyadicCompanion

section ShearDyadicArbitrary

/-!
# Graviterra — independence over every acting field of invariant coefficients

In particular the whole conclusion applies to *arbitrary* fields whose
operators are central in the arithmetic table. The argument uses neither
a concrete description of the center nor a lift for any field element.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms Polynomial

variable {V E K : Type} [AddCommGroup V] [Field K] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  (M : Setup H D C q U) (f : K →+* AddMonoid.End V)
  (hf : ∀ a, Coefficient H D (f a))

private lemma faithful {V K : Type} [AddCommGroup V] [Field K]
    (ρ : K →+* AddMonoid.End V) (a : K) (ha : a ≠ 0) : Injective (ρ a) := by
  have left : LeftInverse (ρ a⁻¹) (ρ a) := by
    intro x
    change (ρ a⁻¹ * ρ a) x = x
    rw [← _root_.map_mul,inv_mul_cancel₀ ha,_root_.map_one]
    rfl
  exact left.injective

private lemma eval_eq (p : K[X]) (Y : AddMonoid.End V) :
    p.eval₂ f Y = polynomial (d := p.natDegree) (fun i => f (p.coeff i.val)) Y := by
  rw [eval₂_eq_sum_range]
  exact (Fin.sum_univ_eq_sum_range (fun i => f (p.coeff i) * Y ^ i) _).symm

include M hf

theorem bijective (p : K[X]) (hp : p ≠ 0) :
    Bijective (p.eval₂ f (U 0) : AddMonoid.End V) := by
  erw [eval_eq]
  exact invertible _ M (fun i => hf _) (faithful f p.leadingCoeff (leadingCoeff_ne_zero.mpr hp))

theorem labelled (p : K[X]) : H.alg.has (ScalarTerms.graph
    (p.eval₂ f (U 0) : AddMonoid.End V)) := by
  erw [eval_eq]
  exact arithmetic _ M.ranks (fun i => (hf _).graph) (M.joint.has (.inr 0))

omit M hf in
private lemma fraction_graph {X Y Z : AddMonoid.End V}
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (inj : Injective Y) (e : Y * Z = X) : H.alg.has (ScalarTerms.graph Z) := by
  have h := H.alg.drop (H.alg.cap
    (H.alg.pull (fun b : Bool => if b then none else some false) hx)
    (H.alg.pull (fun b : Bool => if b then none else some true) hy))
  convert h using 1
  ext u
  change Z (u false) = u true ↔ ∃ v, X (u false) = v ∧ Y (u true) = v
  rw [← e,← inj.eq_iff]
  exact ⟨fun he => ⟨_,he,rfl⟩,fun ⟨_,a,b⟩ => a.trans b.symm⟩

theorem extension :
    ∃ ρ : RatFunc K →+* AddMonoid.End V, ρ RatFunc.X = U 0 ∧
      (∀ a, ρ (RatFunc.C a) = f a) ∧ Family H (fun z => ρ z) := by
  have comm (a : K) : Commute (f a) (U 0 : AddMonoid.End V) :=
    AddMonoidHom.ext ((hf a).stable (U 0) (M.joint.has (.inr 0)) (M.keepU 0))
  let g := eval₂RingHom' f (U 0) comm
  obtain ⟨ρ,hρ⟩ := Hat.extend_scalars (RatFunc K) g (bijective M f hf)
  refine ⟨ρ,?_,?_,?_,?_,?_⟩
  · rw [← RatFunc.algebraMap_X,hρ]
    exact eval₂_X _ _
  · intro a
    rw [← RatFunc.algebraMap_C,hρ]
    exact eval₂_C _ _
  · intro z
    obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (nonZeroDivisors K[X]) z
    have hq := mem_nonZeroDivisors_iff_ne_zero.mp q.property
    rw [mul_comm] at he
    have e := congrArg ρ he
    rw [_root_.map_mul,hρ,hρ] at e
    exact fraction_graph (X := g p) (Y := g q) (labelled M f hf p) (labelled M f hf _)
      (bijective M f hf _ hq).1 e
  · exact fun a b => DFunLike.congr_fun ((Commute.all a b).map ρ).eq
  intro a b ne x e
  apply faithful ρ (a-b) (sub_ne_zero.mpr ne)
  erw [(ρ (a-b)).map_zero,_root_.map_sub]
  exact sub_eq_zero.mpr e

#print axioms bijective
#print axioms labelled
#print axioms extension

end Graviterra.Shear.OrbitTest
end

end ShearDyadicArbitrary
