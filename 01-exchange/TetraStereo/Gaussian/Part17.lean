module

public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part10
public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part15
public import TetraStereo.Gaussian.Part16

@[expose] public section

section ScalarColumnDistance

/-!
# Graviterra — distance to arbitrary binary labels

The least graph distance over the old binary relations is exactly
one minus the mass at degree one, with no simplicity assumptions.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable

def pairIndex : Bool ≃ Index 1 Unit where
  toFun b := if b then (1,()) else (0,())
  invFun p := decide (p.1 = 1)
  left_inv := by decide
  right_inv := by decide

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {P : Set (Bool → Space S)} {Q : Set (Index 1 Unit → Space S)}

theorem list_pair :
    list X {v : Index 1 Unit → Space S | v ∘ pairIndex ∈ P} =
      {v | v ∘ pairIndex ∈ P ∩ ScalarTerms.graph X} := by
  ext v
  apply and_congr_right
  intro _
  rw [res_zero]
  constructor
  · intro h; exact (h (0,())).symm
  intro h p
  obtain ⟨i,j⟩ := p
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  exact Eq.symm h

theorem pair_gain (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) :
    gain X {v : Index 1 Unit → Space S | v ∘ pairIndex ∈ P} =
      1 - ScalarTable.dist (ranked S) P (ScalarTerms.graph X) := by
  rw [gain,list_pair,ScalarTable.dist,graph_rank (ranks S) hx,reindex_rank (ranks S) hp pairIndex,
    reindex_rank (ranks S) ((ambient S).alg.cap hp hx) pairIndex]
  rw [Nat.cast_one]
  let a := rank {v | v ∘ pairIndex ∈ P}
  let b := rank {v | v ∘ pairIndex ∈ P ∩ ScalarTerms.graph X}
  change (1+1)*b - a = 1 - (a + 1 - 2*b)
  ring

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl l hx keep

theorem nearest :
    IsLeast {a : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
      ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = a}
      (1 - (distribution hd cl l hx keep).mass 0) := by
  rw [DegreeLaw.mass_zero,representation]
  constructor
  · obtain ⟨Q,hq,e,_⟩ := maximizer hd cl l hx 1
    have hp := D.pull pairIndex.symm hq
    refine ⟨_,hp,?_⟩
    have a : {v : Index 1 Unit → Space S | (v ∘ pairIndex) ∘ pairIndex.symm ∈ Q} = Q := by
      ext v
      simp [Function.comp_assoc]
    have h := pair_gain hx (hd hp)
    change gain X {v | (v ∘ pairIndex) ∘ pairIndex.symm ∈ Q} = _ at h
    rw [a,e] at h
    linarith only [h]
  rintro _ ⟨P,hp,rfl⟩
  have h := le_potential hd cl l hx (D.pull pairIndex hp)
  rw [pair_gain hx (hd hp)] at h
  linarith only [h]

theorem named_iff_atom : D.has (ScalarTerms.graph X) ↔
    distribution hd cl l hx keep = DegreeLaw.atom 0 := by
  have h := nearest hd cl l hx keep
  constructor
  · intro g
    have a := h.2 ⟨_,g,ScalarTable.dist_self _ _⟩
    apply DegreeLaw.eq_atom (DegreeLaw.initial _)
    rw [← DegreeLaw.mass_zero]
    exact sub_nonpos.mp a
  intro e
  obtain ⟨P,hp,hq⟩ := h.1
  rw [e] at hq
  change ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = 1 - 1 at hq
  rw [sub_self] at hq
  exact (dist_zero (ranks S) (hd hp) hx hq.le) ▸ hp

#print axioms pair_gain
#print axioms nearest
#print axioms named_iff_atom
end Graviterra.ScalarIteration
end

end ScalarColumnDistance

section ScalarRealPoint

/-!
# Graviterra — when one integer degree suffices

A single integer atom has only one possible real law. Specializing
to degree one recognizes the graphs in the observed diagram. The
distance to that diagram is an integral over real degrees.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable MeasureTheory RealDegree ScalarChain

theorem rigid {f : ℝ → ℝ} (h : RealDegree.Profile f) (d : ℕ)
    (s : ∀ n : ℕ, f ((n:ℝ)+1) = (DegreeLaw.atom d).transform n) (q : ℝ) :
    f q = max (q-((d:ℝ)+1)) 0 := by
  have z := s d
  rw [DegreeLaw.point_transform,sub_self,max_self] at z
  rcases le_total q ((d:ℝ)+1) with e|e
  · rw [max_eq_right (sub_nonpos.mpr e)]
    have b : min q 1 ≤ 1 := min_le_right _ _
    exact le_antisymm ((h.mono e).trans_eq z)
      ((h.vanish _ b).symm.trans_le (h.mono (min_le_left _ _)))
  rw [max_eq_left (sub_nonneg.mpr e)]
  obtain ⟨n,hn⟩ := exists_nat_gt q
  have a := h.bound _ _ e
  have b := h.bound q ((n:ℝ)+1) (by linarith only [hn])
  rw [s,DegreeLaw.point_transform,max_eq_left (by linarith only [e,hn] : 0 ≤ (n:ℝ)-d)] at b
  linarith only [z,a,b]

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl l hx keep

theorem point (d : ℕ) :
    distribution hd cl l hx keep = DegreeLaw.atom d ↔
      law D X hd cl keep = Measure.dirac ((d:ℝ)+1) := by
  have s := sample hd cl hx keep l
  have h := real_law hd cl keep
  constructor
  · intro e
    rw [e] at s
    apply h.unique
    refine ⟨?_,?_,?_⟩
    · have a : ¬ (d:ℝ)+1 < 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      simp [a]
    · simp
    intro q
    rw [integral_dirac]
    exact rigid (profile hd cl keep) d s q
  intro e
  rw [e] at h
  apply DegreeLaw.injective
  funext n
  rw [← s,DegreeLaw.point_transform,h.formula,integral_dirac,add_sub_add_right_eq_sub]

theorem graph_iff : D.has (ScalarTerms.graph X) ↔ law D X hd cl keep = Measure.dirac 1 := by
  rw [named_iff_atom hd cl l hx keep,point hd cl l hx keep,Nat.cast_zero,zero_add]

theorem distance :
    IsLeast {a : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
      ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = a}
      (1 - ∫ d, max (2-d) 0 ∂law D X hd cl keep) := by
  have h := nearest hd cl l hx keep
  rw [DegreeLaw.mass_zero,← sample hd cl hx keep l,Nat.cast_one,one_add_one_eq_two,
    (real_law hd cl keep).formula] at h
  exact h

#print axioms rigid
#print axioms point
#print axioms graph_iff
#print axioms distance

end Graviterra.ScalarIteration.History
end

end ScalarRealPoint

section ScalarRealMaximum

/-!
# Graviterra — the greatest maximizing relation at a real length

The discount is a nonnegative reward for overlap with the zero-prefix
subspace. This gives the same invariant maximizer principle as for
ordinary columns. Independent copies attain the exact width bound.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J] {t : ℝ} {P : Set (Index (n+1) J → Space S)}

def targets (X : Space S →+ Space S) (n : ℕ) (J : Type) : Bool → Set (Index (n+1) J → Space S)
  | false => list X univ
  | true => fibre univ

def rewards (n : ℕ) (t : ℝ) : Bool → ℝ
  | false => (n:ℝ)+1+t
  | true => 1-t

theorem as_cost (hp : (ambient S).alg.has P) :
    -profit X t P = ColumnMinimum.value 1 (rewards n t) (targets X n J) P := by
  have a : P ∩ list X univ = list X P := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  have b : P ∩ fibre univ = fibre P := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  simp only [ColumnMinimum.value,Fintype.sum_bool,rewards,targets,a,b,discounted hp]
  ring

omit [Fintype J] in
theorem fibre_copies (s : Finset J) {Q : Set (Index (n+1) Unit → Space S)} :
    fibre (copies Q s) = copies (fibre Q) s := by
  ext v
  constructor
  · intro h j
    exact ⟨fun e => ⟨(h.1 j).1 e,funext fun p => congrFun h.2 (p.1,j)⟩,(h.1 j).2⟩
  intro h
  refine ⟨fun j => ⟨fun e => ((h j).1 e).1,(h j).2⟩,?_⟩
  funext p
  by_cases e : p.2 ∈ s
  · exact congrFun ((h p.2).1 e).2 (p.1,())
  exact congrFun ((h p.2).2 e) (p.1.castSucc,())

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (ht : t ∈ Icc (0:ℝ) 1)
include hd cl l hx keep ht

theorem greatest (n : ℕ) (J : Type) [Fintype J] :
    ∃ P : Set (Index (n+1) J → Space S), D.has P ∧
      (∀ Q : Set (Index (n+1) J → Space S), D.has Q → profit X t Q ≤ profit X t P) ∧
      (∀ Q, D.has Q → profit X t P ≤ profit X t Q → Q ⊆ P) ∧
      ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) → ∀ v ∈ P, T ∘ v ∈ P := by
  have a (i) : 0 ≤ rewards n t i := by
    cases i
    · exact add_nonneg (by positivity : 0 ≤ (n:ℝ)+1) ht.1
    exact sub_nonneg.mpr ht.2
  have b (i) : (ambient S).alg.has (targets X n J i) := by
    cases i
    · exact labeled hx (ambient S).alg.full
    exact fibre_has (ambient S).alg.full
  obtain ⟨P,hp,m,g,k⟩ := ColumnMinimum.weighted hd cl l 1 _ _ a b
  refine ⟨P,hp,?_,?_,?_⟩
  · intro Q hq
    rw [← neg_le_neg_iff,as_cost (hd hp),as_cost (hd hq)]
    exact m _ hq
  · intro Q hq e
    apply g _ hq
    rwa [← as_cost (hd hp),← as_cost (hd hq),neg_le_neg_iff]
  intro T h
  apply k _ h
  intro i v hv
  cases i
  · exact ColumnMinimum.list_stable (ColumnMinimum.commute keep h) hv
  refine ⟨mem_univ _,?_⟩
  funext p
  exact (congrArg T (congrFun hv.2 p)).trans T.map_zero

theorem optimal_width (n : ℕ) (J : Type) [Fintype J] :
    IsGreatest {v : ℝ | ∃ P : Set (Index (n+1) J → Space S), D.has P ∧ profit X t P = v}
      ((Fintype.card J : ℝ)*curve D X ((n:ℝ)+1+t)) := by
  obtain ⟨P,hp,m,_,_⟩ := greatest hd cl l hx keep ht n Unit
  have e := le_antisymm (test_le hd cl hx keep ht hp) ((upper_iff hd cl hx keep ht).mpr m)
  refine ⟨⟨_,copies_old hp Finset.univ,?_⟩,?_⟩
  · rw [← e,discounted (hd (copies_old hp _)),discounted (hd hp),copies_list,fibre_copies,
      copies_rank (labeled hx (hd hp)),copies_rank (fibre_has (hd hp)),copies_rank (hd hp),Finset.card_univ]
    ring
  rintro _ ⟨Q,hq,rfl⟩
  exact per_input hx ht hd cl keep hq

#print axioms as_cost
#print axioms fibre_copies
#print axioms greatest
#print axioms optimal_width

end Graviterra.ScalarIteration.History
end

end ScalarRealMaximum

section ScalarEmbedding

/-!
# Graviterra — an embedding into the hidden action forces the generic ranks

The intertwining function need not be assumed additive, surjective or
rank preserving. It is enough that it preserve and reflect membership in
the old predicates. The graph condition is on the candidate action itself.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function ScalarTerms ScalarTable Hat
variable {S : Hat.System} {D : Old (Space S)} {X Y : Space S →+ Space S}

def Embeds (D : Old (Space S)) (X Y : Space S →+ Space S) : Prop :=
  ∃ g : Space S → Space S, (∀ x, g (X x) = Y (g x)) ∧
    ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P

theorem Embeds.keep (e : Embeds D X Y) (h : Preserves D Y) : Preserves D X := by
  obtain ⟨g,eq,fix⟩ := e
  intro I _ P hp v hv
  apply (fix hp _).mpr
  have he : g ∘ (X ∘ v) = Y ∘ (g ∘ v) := funext fun _ => eq _
  rw [he]
  exact h hp _ ((fix hp v).mp hv)

theorem Embeds.avoids (e : Embeds D X Y) (h : Avoids D Y) : Avoids D X := by
  obtain ⟨g,eq,fix⟩ := e
  intro I J _ _ P Z hp hz i o det v hv hX
  apply (fix hz _).mpr
  refine h hp hz i o det (g ∘ v) ((fix hp v).mp hv) ?_
  exact funext fun j => (congrArg g (congrFun hX j)).trans (eq _)

theorem Admissible.of_embedding (a : Admissible D Y)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (e : Embeds D X Y) :
    Admissible D X := ⟨hx,e.keep a.keep,e.avoids a.avoids⟩

variable {E : Type} {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}
  [Module ℚ (Space S)] (M : Setup (ambient S) D C q U) (l : WithLinear D ℚ)

include M l

theorem admissible : Admissible D (U 0) :=
  ⟨M.full.has (.inr 0),M.keepU 0,M.avoids l⟩

theorem of_embedding (cl : ScalarGenerated.Closed (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (e : Embeds D X (U 0)) :
    Agrees (ranked S) D (U 0) X :=
  agrees M.old cl (admissible M l) ((admissible M l).of_embedding hx e)

#print axioms Embeds.keep
#print axioms Embeds.avoids
#print axioms Admissible.of_embedding
#print axioms admissible
#print axioms of_embedding

end Graviterra.ScalarChain
end

end ScalarEmbedding

section ScalarSingleFormula

/-!
# Graviterra — finite tests for two interpretations of a single graph

A common old predicate is tested with the same operator on both marked
outputs. The two interpretations use X throughout or Y throughout. Thus
one-operator rank agreement already identifies every finite formula in
every arity. No observation involving both operators is needed.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarPairs ScalarWitness

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} {n : ℕ}

def Formula (D : Old V) (X Y : V →+ V) (P : Pair V I) : Prop :=
  ∃ (n : ℕ) (R : Set (Sorts I n → V)), D.has R ∧
    P false = see X X R ∧ P true = see Y Y R

structure Match (H : Ambient S) (D : Old V) (X Y : V →+ V) : Prop where
  incl : InAmbient H D
  left : H.alg.has (ScalarTerms.graph X)
  right : H.alg.has (ScalarTerms.graph Y)
  agrees : Agrees S D X Y

theorem Match.symm (h : Match H D X Y) : Match H D Y X :=
  ⟨h.incl,h.right,h.left,Agrees.symm h.agrees⟩

def input : Bool × Fin n → Sorts I n := fun p => .inr (none,p.2)
def output : Bool × Fin n → Sorts I n := fun p => .inr (some p.1,p.2)

theorem response_eq (R : Set (Sorts I n → V)) (X : V →+ V) :
    response R input output Sum.inl X = see X X R := by
  ext u
  constructor
  · rintro ⟨v,⟨hv,he⟩,rfl⟩
    let w : Fin n → V := fun j => v (.inr (none,j))
    have eq : Sum.elim (select Sum.inl v) (triple X X w) = v := by
      funext i
      rcases i with _|⟨_|(_|_),j⟩
      · rfl
      · rfl
      · exact ((res_zero ..).mp he (false,j)).symm
      exact ((res_zero ..).mp he (true,j)).symm
    exact ⟨w,eq.symm ▸ hv⟩
  rintro ⟨w,hw⟩
  refine ⟨_,⟨hw,(res_zero ..).mpr ?_⟩,rfl⟩
  rintro ⟨(_|_),j⟩ <;> rfl

variable {P Q : Pair V I} [Fintype I] [Fintype J]

theorem Formula.fixed {R : Set (I → V)} (h : D.has R) : Formula D X Y (fun _ => R) := by
  refine ⟨0,_,D.pull (Sum.inl : I → Sorts I 0) h,?_,?_⟩ <;>
    exact Set.ext fun _ => ⟨fun hu => ⟨0,hu⟩,fun ⟨_,hu⟩ => hu⟩

theorem Formula.graph (D : Old V) (X Y : V →+ V) : Formula D X Y (graphPair (pairOp X Y)) :=
  ⟨1,_,pin_old D false,(pin_test _ _ false).symm,(pin_test _ _ false).symm⟩

theorem Formula.conj (hp : Formula D X Y P) (hq : Formula D X Y Q) :
    Formula D X Y (cap P Q) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  obtain ⟨m,T,ht,c,d⟩ := hq
  refine ⟨n+m,_,D.cap (D.pull (weaken (Fin.castAdd m)) hr)
    (D.pull (weaken (Fin.natAdd n)) ht),?_,?_⟩
  · simp only [cap,a,c,merge]
  simp only [cap,b,d,merge]

theorem Formula.sub (f : I → Option J) (hp : Formula D X Y P) :
    Formula D X Y (fun b => {v | plug v 0 ∘ f ∈ P b}) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  refine ⟨n,_,D.sub (ScalarTerms.along f) hr,?_,?_⟩
  · ext u
    simp only [a,see,mem_ofPred_eq,along_apply]
  ext u
  simp only [b,see,mem_ofPred_eq,along_apply]

theorem Formula.drop {P : Pair V (Option I)} (hp : Formula D X Y P) :
    Formula D X Y (forget P) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  refine ⟨n,_,D.drop (D.pull shuffle hr),?_,?_⟩
  · ext u
    simp only [forget,a,see,mem_ofPred_eq,shuffle_apply]
    exact exists_comm
  ext u
  simp only [forget,b,see,mem_ofPred_eq,shuffle_apply]
  exact exists_comm

variable (h : Match H D X Y)
include h

theorem Formula.present (hp : Formula D X Y P) (b : Bool) : H.alg.has (P b) := by
  obtain ⟨n,R,hr,e,r⟩ := hp
  cases b with
  | false => rw [e]; exact H.alg.observe (h.incl hr) h.left h.left
  | true => rw [r]; exact H.alg.observe (h.incl hr) h.right h.right

theorem Formula.rank (hp : Formula D X Y P) : S.G.d (P false) = S.G.d (P true) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  have e := h.agrees hr input output Sum.inl
  rw [score,score,response_eq,response_eq] at e
  rwa [a,b]

theorem Formula.distance (hp : Formula D X Y P) (hq : Formula D X Y Q) :
    ScalarTable.dist S (P false) (Q false) = ScalarTable.dist S (P true) (Q true) := by
  have t : S.G.d (P false ∩ Q false) = S.G.d (P true ∩ Q true) := (hp.conj hq).rank h
  unfold ScalarTable.dist
  rw [hp.rank h,hq.rank h,t]

#print axioms response_eq
#print axioms Formula.graph
#print axioms Formula.conj
#print axioms Formula.sub
#print axioms Formula.drop
#print axioms Formula.rank
#print axioms Formula.distance

end Graviterra.ScalarSingle
end

end ScalarSingleFormula

section ScalarPairedLimits

/-!
# Graviterra — the rank closure of paired formulas

Rank limits must use the same approximating test in both orientations.
These pairs still form a language and agree in rank, in distance and in
inclusion. The operator implementing them need not have an arithmetic graph.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs ScalarTable
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V} {P Q : Pair V I}
  {X Y : Set (I → V)} [Fintype I] [Fintype J]

def flip (P : Pair V I) : Pair V I := fun b => P (!b)

lemma turn (hp : term D F P) : term D F (flip P) := by
  obtain ⟨n,R,hr,rfl⟩ := hp
  let f : Sorts I n → Sorts I n := Sum.map id (Prod.map (Option.map Bool.not) id)
  refine ⟨n,_,D.pull f hr,?_⟩
  ext b u
  have eq (w : Fin n → V) : Sum.elim u (triple (F b) (F (!b)) w) ∘ f =
      Sum.elim u (triple (F (!b)) (F (!(!b))) w) := by
    funext i
    rcases i with _|⟨_|(_|_),i⟩ <;> cases b <;> rfl
  simp only [flip,two,see,mem_ofPred_eq,eq]

structure Limits (H : Ambient S) (D : Old V) (F : Bool → V → V) (P : Pair V I) : Prop where
  has : ∀ b, H.alg.has (P b)
  approx : ∀ ε : ℝ, 0 < ε → ∃ R, term D F R ∧ ∀ b, ScalarTable.dist S (P b) (R b) < ε

theorem Limits.turn (hp : Limits H D F P) : Limits H D F (flip P) := by
  refine ⟨fun b => hp.has (!b),?_⟩
  intro ε hε
  obtain ⟨R,hr,near⟩ := hp.approx ε hε
  exact ⟨flip R,ScalarJoint.turn hr,fun b => near (!b)⟩

variable (T : Ranks H) (h : Facts H D F)
include h in
lemma basic (hp : term D F P) : Limits H D F P :=
  ⟨present h hp,fun _ hε => ⟨P,hp,fun _ => (dist_self _ _).trans_lt hε⟩⟩

include T in
theorem rank_le (hx : H.alg.has X) (hy : H.alg.has Y) :
    S.G.d X - S.G.d Y ≤ ScalarTable.dist S X Y := by
  unfold ScalarTable.dist
  linarith only [ScalarTable.mono T (H.alg.cap hx hy) hy inter_subset_right]

include T h

theorem Limits.conj (hp : Limits H D F P) (hq : Limits H D F Q) :
    Limits H D F (cap P Q) := by
  refine ⟨fun b => H.alg.cap (hp.has b) (hq.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,da⟩ := hp.approx _ (half_pos hε)
  obtain ⟨B,hb,db⟩ := hq.approx _ (half_pos hε)
  refine ⟨_,ScalarTerms.conj D F ha hb,fun b => ?_⟩
  exact (inter_both T (hp.has b) (hq.has b) (present h ha b) (present h hb b)).trans_lt
    (by linarith only [da b,db b])

theorem Limits.sub (f : I → Option J) (hp : Limits H D F P) :
    Limits H D F (fun b => {v | plug v 0 ∘ f ∈ P b}) := by
  refine ⟨fun b => H.alg.sub f (hp.has b),?_⟩
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.approx ε hε
  exact ⟨_,ScalarTerms.sub D F f hq,fun b =>
    (sub_dist T f (hp.has b) (present h hq b)).trans_lt (d b)⟩

theorem Limits.pull (f : I → J) (hp : Limits H D F P) : Limits H D F (subst f P) :=
  hp.sub T h (some ∘ f)

theorem Limits.drop {R : Pair V (Option I)} (hp : Limits H D F R) :
    Limits H D F (forget R) := by
  refine ⟨fun b => H.alg.drop (hp.has b),?_⟩
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.approx ε hε
  exact ⟨_,ScalarTerms.drop D F hq,fun b =>
    (drop_dist T (hp.has b) (present h hq b)).trans_lt (d b)⟩

theorem Limits.direction {R : Pair V (Option I)} (hp : Limits H D F R) :
    Limits H D F (one (fun b => vert (R b))) := by
  let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
  have he (v : Unit → V) : plug v 0 ∘ f = plug (0 : I → V) (v ()) := by
    ext i
    cases i <;> rfl
  have hh := hp.sub T h f
  simp only [he] at hh
  exact hh

theorem Limits.rank (hp : Limits H D F P) (b c : Bool) :
    S.G.d (P b) = S.G.d (P c) := by
  suffices le : ∀ b c, S.G.d (P b) ≤ S.G.d (P c) from le_antisymm (le b c) (le c b)
  intro a d
  by_contra! ne
  obtain ⟨R,hr,near⟩ := hp.approx _ (half_pos (sub_pos.mpr ne))
  have l := (rank_le T (hp.has a) (present h hr a)).trans_lt (near a)
  have r := rank_le T (present h hr d) (hp.has d)
  rw [dist_symm] at r
  linarith only [l,r.trans_lt (near d),term_rank T h a d hr]

theorem Limits.distance (hp : Limits H D F P) (hq : Limits H D F Q) (b c : Bool) :
    ScalarTable.dist S (P b) (Q b) = ScalarTable.dist S (P c) (Q c) := by
  have t : S.G.d (P b ∩ Q b) = S.G.d (P c ∩ Q c) := (hp.conj T h hq).rank T h b c
  unfold ScalarTable.dist
  rw [hp.rank T h b c,hq.rank T h b c,t]

theorem Limits.unique (hp : Limits H D F P) (hq : Limits H D F Q) (b : Bool)
    (eq : P b = Q b) : P = Q := by
  funext c
  apply dist_zero T (hp.has c) (hq.has c)
  rw [hp.distance T h hq c b,eq,ScalarTable.dist_self]

#print axioms turn
#print axioms Limits.conj
#print axioms Limits.sub
#print axioms Limits.drop
#print axioms Limits.rank
#print axioms Limits.distance
#print axioms Limits.unique

end Graviterra.ScalarJoint
end

end ScalarPairedLimits

section ScalarSingleLimits

/-!
# Graviterra — closing matched single-operator tests

The two limiting predicates must be approximated by the same sequence
of tests. Their ranks, pairwise distances and inclusions still agree.
Reversing the pair reverses the two interpretations.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarPairs ScalarWitness
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} {P Q : Pair V I}
  [Fintype I] [Fintype J]

structure Limits (H : Ambient S) (D : Old V) (X Y : V →+ V) (P : Pair V I) : Prop where
  has : ∀ b, H.alg.has (P b)
  approx : ∀ ε : ℝ, 0 < ε → ∃ R, Formula D X Y R ∧ ∀ b, ScalarTable.dist S (P b) (R b) < ε

omit [Fintype I] in
theorem Limits.symm (hp : Limits H D X Y P) : Limits H D Y X (ScalarJoint.flip P) := by
  refine ⟨fun b => hp.has (!b),?_⟩
  intro ε hε
  obtain ⟨R,⟨n,T,ht,a,b⟩,d⟩ := hp.approx ε hε
  exact ⟨ScalarJoint.flip R,⟨n,T,ht,b,a⟩,fun i => d (!i)⟩

variable (T : Ranks H) (h : Match H D X Y)

include h in
theorem Formula.limits (hp : Formula D X Y P) : Limits H D X Y P :=
  ⟨hp.present h,fun _ hε => ⟨P,hp,fun _ => (ScalarTable.dist_self _ _).trans_lt hε⟩⟩

include T h

theorem Limits.conj (hp : Limits H D X Y P) (hq : Limits H D X Y Q) :
    Limits H D X Y (cap P Q) := by
  refine ⟨fun b => H.alg.cap (hp.has b) (hq.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,da⟩ := hp.approx _ (half_pos hε)
  obtain ⟨B,hb,db⟩ := hq.approx _ (half_pos hε)
  refine ⟨_,ha.conj hb,fun b => ?_⟩
  exact (inter_both T (hp.has b) (hq.has b) (ha.present h b) (hb.present h b)).trans_lt
    (by linarith only [da b,db b])

theorem Limits.sub (f : I → Option J) (hp : Limits H D X Y P) :
    Limits H D X Y (fun b => {v | plug v 0 ∘ f ∈ P b}) := by
  refine ⟨fun b => H.alg.sub f (hp.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,d⟩ := hp.approx ε hε
  exact ⟨_,ha.sub f,fun b => (sub_dist T f (hp.has b) (ha.present h b)).trans_lt (d b)⟩

theorem Limits.drop {P : Pair V (Option I)} (hp : Limits H D X Y P) :
    Limits H D X Y (forget P) := by
  refine ⟨fun b => H.alg.drop (hp.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,d⟩ := hp.approx ε hε
  exact ⟨_,ha.drop,fun b => (drop_dist T (hp.has b) (ha.present h b)).trans_lt (d b)⟩

theorem Limits.direction {P : Pair V (Option I)} (hp : Limits H D X Y P) :
    Limits H D X Y (one (fun b => vert (P b))) := by
  let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
  have he (v : Unit → V) : plug v 0 ∘ f = plug (0 : I → V) (v ()) := by
    ext i
    cases i <;> rfl
  have a := hp.sub T h f
  simp only [he] at a
  exact a

private theorem Limits.rank_le (hp : Limits H D X Y P) : S.G.d (P false) ≤ S.G.d (P true) := by
  by_contra! ne
  obtain ⟨R,hr,near⟩ := hp.approx _ (half_pos (sub_pos.mpr ne))
  have l := (ScalarJoint.rank_le T (hp.has false) (hr.present h false)).trans_lt (near false)
  have r := ScalarJoint.rank_le T (hr.present h true) (hp.has true)
  rw [dist_symm] at r
  linarith only [l,r.trans_lt (near true),hr.rank h]

theorem Limits.rank (hp : Limits H D X Y P) : S.G.d (P false) = S.G.d (P true) :=
  le_antisymm (hp.rank_le T h) (hp.symm.rank_le T h.symm)

theorem Limits.distance (hp : Limits H D X Y P) (hq : Limits H D X Y Q) :
    ScalarTable.dist S (P false) (Q false) = ScalarTable.dist S (P true) (Q true) := by
  have t : S.G.d (P false ∩ Q false) = S.G.d (P true ∩ Q true) := (hp.conj T h hq).rank T h
  unfold ScalarTable.dist
  rw [hp.rank T h,hq.rank T h,t]

theorem Limits.unique (hp : Limits H D X Y P) (hq : Limits H D X Y Q)
    (eq : P false = Q false) : P = Q := by
  funext b
  cases b
  · exact eq
  apply dist_zero T (hp.has true) (hq.has true)
  rw [← hp.distance T h hq,eq,ScalarTable.dist_self]

#print axioms Formula.limits
#print axioms Limits.symm
#print axioms Limits.conj
#print axioms Limits.sub
#print axioms Limits.drop
#print axioms Limits.rank
#print axioms Limits.distance
#print axioms Limits.unique

end Graviterra.ScalarSingle
end

end ScalarSingleLimits

section ScalarSingleLanguage

/-!
# Graviterra — one common linear map implements all matched predicates

The two models use a single added graph interpreted differently on each
side. The lifting theorem now realizes the entire completed correspondence
by one linear equivalence, with no commutation hypothesis on the graphs.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarPairs ScalarWitness Cardinal
open scoped Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} (T : Ranks H) (h : Match H D X Y)

def basis : Basis S where
  test P := Limits H D X Y (one P)
  unary hp b := read_unary H (hp.has b)
  rank := by
    intro P hp b c
    have he := hp.rank T h
    rw [T.one (hp.has false),T.one (hp.has true)] at he
    cases b <;> cases c
    · rfl
    · exact he
    · exact he.symm
    rfl
  full := Formula.limits h (Formula.fixed D.full)
  conj hp hq := hp.conj T h hq

def pairs : System S where
  basis := basis T h
  term := Limits H D X Y
  full := Formula.limits h (Formula.fixed D.full)
  conj hp hq := hp.conj T h hq
  pull f := fun hp => hp.sub T h (some ∘ f)
  drop hp := hp.drop T h
  direction hp := hp.direction T h
  label hp b := H.label (hp.has b)
  zero hp b := H.zero (hp.has b)
  diff hp b := H.diff (hp.has b)
  add := by
    intro I _ P hp b u v hu hv
    have ht := hp.has b
    simpa only [zero_sub,sub_neg_eq_add] using H.diff ht hu (H.diff ht (H.zero ht) hv)

variable (K : Type) [Field K] [Module K V]

theorem linear (l : WithLinear D K) : Linear (pairs T h) K :=
  ⟨fun a => Formula.limits h (Formula.fixed (l.scalar a)),
    Formula.limits h (Formula.fixed l.sum)⟩

def Implements (H : Ambient S) (D : Old V) (X Y : V →+ V) (g : V ≃ₗ[K] V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Pair V I}, Limits H D X Y P →
    ∀ u, u ∈ P false ↔ g ∘ u ∈ P true

include T h in
theorem implement (l : WithLinear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V, Implements K H D X Y g :=
  ScalarPairs.implement (pairs T h) K (linear T h K l) hκ size

variable {K} {g : V ≃ₗ[K] V} [Fintype I] {P : Pair V I}

theorem Implements.setwise (hg : Implements K H D X Y g) (hp : Limits H D X Y P) :
    (fun v => g ∘ v) '' P false = P true := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (hg hp v).mp hv
  intro hu
  have e : g ∘ (g.symm ∘ u) = u := funext fun _ => g.apply_symm_apply _
  exact ⟨_,(hg hp _).mpr (e.symm ▸ hu),e⟩

include h in
theorem Implements.maps (hg : Implements K H D X Y g) (x : V) : g (X x) = Y (g x) :=
  ((hg (Formula.limits h (Formula.graph D X Y)) (ScalarLift.pair x (X x))).mp rfl).symm

include h in
theorem Implements.fixed (hg : Implements K H D X Y g) {P : Set (I → V)} (hp : D.has P) :
    ∀ u, u ∈ P ↔ g ∘ u ∈ P := hg (Formula.limits h (Formula.fixed hp))

#print axioms pairs
#print axioms implement
#print axioms Implements.setwise
#print axioms Implements.maps
#print axioms Implements.fixed

end Graviterra.ScalarSingle
end

end ScalarSingleLanguage

section ScalarJointLanguage

/-!
# Graviterra — implementing the completed joint diagram

The same rational linear isomorphism exchanges every pair of limits,
including tests with both operators as parameters. Passing to two
copies produces an involution that still exchanges all the pairs.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs ScalarTable ScalarExchange
open Cardinal
open scoped Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V}
  (T : Ranks H) (h : Facts H D F)

def basis : Basis S where
  test P := Limits H D F (one P)
  unary hp b := read_unary H (hp.has b)
  rank := by
    intro P hp b c
    have he := hp.rank T h b c
    rw [T.one (hp.has b),T.one (hp.has c)] at he
    exact he
  full := basic h (old D F D.full)
  conj hp hq := hp.conj T h hq

def pairs : System S where
  basis := basis T h
  term := Limits H D F
  full := basic h (old D F D.full)
  conj hp hq := hp.conj T h hq
  pull f := Limits.pull T h f
  drop hp := hp.drop T h
  direction hp := hp.direction T h
  label hp b := H.label (hp.has b)
  zero hp b := H.zero (hp.has b)
  diff hp b := H.diff (hp.has b)
  add := by
    intro I _ P hp b u v hu hv
    have ht := hp.has b
    simpa only [zero_sub, sub_neg_eq_add] using H.diff ht hu (H.diff ht (H.zero ht) hv)

variable (K : Type) [Field K] [Module K V]

theorem linear (l : WithLinear D K) : Linear (pairs T h) K :=
  ⟨fun a => basic h (old D F (l.scalar a)),basic h (old D F l.sum)⟩

def Implements (H : Ambient S) (D : Old V) (F : Bool → V → V) (g : V ≃ₗ[K] V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Pair V I}, Limits H D F P →
    ∀ u, u ∈ P false ↔ g ∘ u ∈ P true

include T h in
theorem implement (l : WithLinear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V, Implements K H D F g :=
  ScalarPairs.implement (pairs T h) K (linear T h K l) hκ size

variable {K} {g : V ≃ₗ[K] V} [Fintype I] {P : Pair V I}

theorem Implements.doubled (hg : Implements K H D F g) (hp : Limits H D F P)
    (u : I → V × V) : onBoth (P false) u ↔ onBoth (P true) (swapWith g ∘ u) := by
  have right := hg hp (Prod.fst ∘ u)
  have left : g.symm ∘ (Prod.snd ∘ u) ∈ P true ↔ Prod.snd ∘ u ∈ P false := by
    have hs : g ∘ (g.symm ∘ (Prod.snd ∘ u)) = Prod.snd ∘ u :=
      funext fun _ => g.apply_symm_apply _
    have e := hg hp.turn (g.symm ∘ (Prod.snd ∘ u))
    rw [hs] at e
    exact e
  exact ⟨fun h => ⟨left.mpr h.2,right.mp h.1⟩,fun h => ⟨right.mpr h.2,left.mp h.1⟩⟩

theorem Implements.setwise (hg : Implements K H D F g) (hp : Limits H D F P) (b : Bool) :
    (fun v => g ∘ v) '' P b = P (!b) := by
  have h (v) : v ∈ P b ↔ g ∘ v ∈ P (!b) := by
    cases b
    · exact hg hp v
    exact hg hp.turn v
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (h v).mp hv
  intro hu
  have e : g ∘ (g.symm ∘ u) = u := funext fun _ => g.apply_symm_apply _
  exact ⟨_,(h _).mpr (e.symm ▸ hu),e⟩

#print axioms pairs
#print axioms implement
#print axioms Implements.doubled
#print axioms Implements.setwise

end Graviterra.ScalarJoint
end

end ScalarJointLanguage

section ScalarJointDiagram

/-!
# Graviterra — the least closed diagram containing both graphs

The finite fragment and its rank completion are defined regardless of
whether there is a symmetry. The paired completion maps into that diagram
in either orientation. Completeness supplies the converse on the hats.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs ScalarTable
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V}

def finite (D : Old V) (F : Bool → V → V) : Old V where
  has := fun X => ∃ R, term D F R ∧ R false = X
  full := ⟨_,old D F D.full,rfl⟩
  cap := by
    rintro I _ _ _ ⟨P,hp,rfl⟩ ⟨Q,hq,rfl⟩
    exact ⟨_,ScalarTerms.conj D F hp hq,rfl⟩
  sub := by
    rintro I J _ _ f _ ⟨P,hp,rfl⟩
    exact ⟨_,ScalarTerms.sub D F f hp,rfl⟩
  drop := by
    rintro I _ _ ⟨P,hp,rfl⟩
    exact ⟨_,ScalarTerms.drop D F hp,rfl⟩
  diag := ⟨_,old D F D.diag,rfl⟩

theorem includes (F : Bool → V → V) [Fintype I] {X : Set (I → V)} (hx : D.has X) :
    (finite D F).has X := ⟨_,old D F hx,rfl⟩

theorem adjoins (D : Old V) (F : Bool → V → V) (b : Bool) :
    (finite D F).has (ScalarTerms.graph (F b)) := by
  cases b
  · exact ⟨_,(graphs D F).1,rfl⟩
  exact ⟨_,(graphs D F).2,rfl⟩

def Contains (D B : Old V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → B.has P

theorem least {B : Old V} (inc : Contains D B) (hg : ∀ b, B.has (ScalarTerms.graph (F b))) :
    Contains (finite D F) B := by
  rintro I _ _ ⟨_,⟨n,R,hr,rfl⟩,rfl⟩
  exact B.observe (inc hr) (hg false) (hg true)

theorem inc (hd : InAmbient H D) (hg : ∀ b, H.alg.has (ScalarTerms.graph (F b))) :
    InAmbient H (finite D F) :=
  least (B := H.alg) hd hg

def Full (H : Ambient S) (D : Old V) (F : Bool → V → V) (X : Set (I → V)) : Prop :=
  H.alg.has X ∧ ScalarClosed.Approximated S (finite D F) X

variable (T : Ranks H) (hd : InAmbient H D) (hg : ∀ b, H.alg.has (ScalarTerms.graph (F b)))

def complete : Old V := ScalarClosed.closure T (inc hd hg)

theorem description (X : Set (I → V)) : (complete T hd hg).has X ↔ Full H D F X :=
  Iff.rfl

theorem closed : ScalarGenerated.Closed H (complete T hd hg) :=
  fun {_} [_] {_} => ScalarClosed.closed T (inc hd hg)

theorem extend : Contains D (complete T hd hg) :=
  fun {_} [_] {_} hp => ScalarClosed.into T (inc hd hg) (includes F hp)

theorem names (b : Bool) : (complete T hd hg).has (ScalarTerms.graph (F b)) :=
  ScalarClosed.into T (inc hd hg) (adjoins D F b)

theorem minimal {B : Old V} (cl : ScalarGenerated.Closed H B) (hi : Contains D B)
    (graphs : ∀ b, B.has (ScalarTerms.graph (F b))) : Contains (complete T hd hg) B := by
  intro J _ P hp
  apply cl hp.1
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.2 ε hε
  exact ⟨_,least hi graphs hq,d⟩

theorem Limits.full [Fintype I] {P : Pair V I} (hp : Limits H D F P) (b : Bool) :
    Full H D F (P b) := by
  refine ⟨hp.has b,?_⟩
  intro ε hε
  obtain ⟨R,hr,d⟩ := hp.approx ε hε
  refine ⟨R b,?_,d b⟩
  cases b
  · exact ⟨R,hr,rfl⟩
  exact ⟨flip R,ScalarJoint.turn hr,rfl⟩

#print axioms finite
#print axioms adjoins
#print axioms least
#print axioms closed
#print axioms minimal
#print axioms Limits.full

end Graviterra.ScalarJoint
end

end ScalarJointDiagram

section ScalarJointComplete

/-!
# Graviterra — no missing predicate in the completed exchange

Completeness of the arithmetic rank metric turns the finite term
isometry into a total correspondence on the least closed diagram
with both graphs. Existence as literal arithmetic subspaces matters.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function Filter ScalarTerms ScalarPairs ScalarTable Hat
open scoped Topology
attribute [local instance] Hat.rankMetric

variable {S : Hat.System} {D : Old (Space S)} {F : Bool → Space S → Space S}
  {I : Type} [Fintype I] {X : Set (I → Space S)} (h : Facts (ambient S) D F)

include h

theorem partner (hx : Full (ambient S) D F X) :
    ∃! P : Pair (Space S) I, Limits (ambient S) D F P ∧ P false = X := by
  have near (n : ℕ) : ∃ P, term D F P ∧ ScalarTable.dist (ranked S) X (P false) < tol n := by
    obtain ⟨_,⟨P,hp,rfl⟩,e⟩ := hx.2 _ (tol_pos n)
    exact ⟨P,hp,e⟩
  choose P hp d using near
  let Y : ℕ → Object S I := fun n => ⟨P n true,present h (hp n) true⟩
  have cauchy : CauchySeq Y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tol_zero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro m hm n hn
    change ScalarTable.dist (ranked S) (P m true) (P n true) < ε
    rw [term_distance (ranks S) h true false (hp m) (hp n)]
    apply (triangle (ranks S) (present h (hp m) false) hx.1 (present h (hp n) false)).trans_lt
    rw [dist_symm]
    linarith only [(d m).trans (hN m hm),(d n).trans (hN n hn)]
  let _ := rank_complete S I
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete cauchy
  let R : Pair (Space S) I := fun b => if b then Z.val else X
  have hr : Limits (ambient S) D F R := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact hx.1
      exact Z.property
    intro ε hε
    obtain ⟨i,hi,hi'⟩ := ((tol_zero.eventually (gt_mem_nhds hε)).and
      ((Metric.tendsto_nhds.mp hz) ε hε)).exists
    refine ⟨P i,hp i,?_⟩
    rintro (_|_)
    · exact (d i).trans hi
    rw [dist_symm]
    exact hi'
  refine ⟨R,⟨hr,rfl⟩,?_⟩
  exact fun Q hq => hq.1.unique (ranks S) h hr false hq.2

theorem full_iff : Full (ambient S) D F X ↔
    ∃ P : Pair (Space S) I, Limits (ambient S) D F P ∧ P false = X := by
  constructor
  · exact fun hx => (partner h hx).exists
  rintro ⟨P,hp,rfl⟩
  exact hp.full false

#print axioms partner
#print axioms full_iff

end Graviterra.ScalarJoint
end

end ScalarJointComplete

section ScalarSingleComplete

/-!
# Graviterra — the least closed diagram adjoining a single graph

Use the existing two-graph completion with both parameters equal. The
finite correspondence between different interpretations is an isometry.
Completeness of the arithmetic rank metric gives every predicate a unique
partner in the other diagram.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Set Function ScalarTerms ScalarTable ScalarPairs

section
open ScalarMeets
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V}

def Full (H : Ambient S) (D : Old V) (X : V →+ V) (P : Set (I → V)) : Prop :=
  ScalarJoint.Full H D (fun _ => X) P

variable (T : Ranks H) (hd : InAmbient H D) (hx : H.alg.has (ScalarTerms.graph X))

def complete : Old V := ScalarJoint.complete (F := fun _ => X) T hd (fun _ => hx)

theorem description (P : Set (I → V)) : (complete T hd hx).has P ↔ Full H D X P := Iff.rfl

theorem closed : ScalarGenerated.Closed H (complete T hd hx) :=
  ScalarJoint.closed (F := fun _ => X) T hd (fun _ => hx)

theorem extend : ScalarJoint.Contains D (complete T hd hx) :=
  ScalarJoint.extend (F := fun _ => X) T hd (fun _ => hx)

theorem names : (complete T hd hx).has (ScalarTerms.graph X) :=
  ScalarJoint.names (F := fun _ => X) T hd (fun _ => hx) false

theorem minimal {B : Old V} (cl : ScalarGenerated.Closed H B) (hi : ScalarJoint.Contains D B)
    (hg : B.has (ScalarTerms.graph X)) : ScalarJoint.Contains (complete T hd hx) B :=
  ScalarJoint.minimal (F := fun _ => X) T hd (fun _ => hx) cl hi (fun _ => hg)

theorem Limits.full {P : Pair V I} (hp : Limits H D X Y P) : Full H D X (P false) := by
  refine ⟨hp.has false,?_⟩
  intro ε hε
  obtain ⟨A,⟨n,R,hr,a,_⟩,d⟩ := hp.approx ε hε
  exact ⟨A false,⟨two (fun _ => X) R,⟨n,R,hr,rfl⟩,a.symm⟩,d false⟩

end

open Filter Hat
open scoped Topology
attribute [local instance] Hat.rankMetric
variable {S : Hat.System} {D : Old (Space S)} {X Y : Space S →+ Space S}
  {I : Type} [Fintype I] {A : Set (I → Space S)}
  (h : Match (ambient S) D X Y)

include h

theorem partner (ha : Full (ambient S) D X A) :
    ∃! P : Pair (Space S) I, Limits (ambient S) D X Y P ∧ P false = A := by
  have near (n : ℕ) : ∃ P, Formula D X Y P ∧
      ScalarTable.dist (ranked S) A (P false) < tol n := by
    obtain ⟨_,⟨_,⟨m,R,hr,rfl⟩,rfl⟩,e⟩ := ha.2 _ (tol_pos n)
    exact ⟨fun b => if b then see Y Y R else see X X R,⟨m,R,hr,rfl,rfl⟩,e⟩
  choose P hp d using near
  let B : ℕ → Object S I := fun n => ⟨P n true,(hp n).present h true⟩
  have cauchy : CauchySeq B := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tol_zero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro m hm n hn
    change ScalarTable.dist (ranked S) (P m true) (P n true) < ε
    rw [← (hp m).distance h (hp n)]
    apply (triangle (ranks S) ((hp m).present h false) ha.1 ((hp n).present h false)).trans_lt
    rw [dist_symm]
    linarith only [(d m).trans (hN m hm),(d n).trans (hN n hn)]
  let _ := rank_complete S I
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete cauchy
  let R : Pair (Space S) I := fun b => if b then Z.val else A
  have hr : Limits (ambient S) D X Y R := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact ha.1
      exact Z.property
    intro ε hε
    obtain ⟨i,hi,hi'⟩ := ((tol_zero.eventually (gt_mem_nhds hε)).and
      ((Metric.tendsto_nhds.mp hz) ε hε)).exists
    refine ⟨P i,hp i,?_⟩
    rintro (_|_)
    · exact (d i).trans hi
    rw [dist_symm]
    exact hi'
  exact ⟨R,⟨hr,rfl⟩,fun Q hq => hq.1.unique (ranks S) h hr hq.2⟩

theorem full_iff : Full (ambient S) D X A ↔
    ∃ P : Pair (Space S) I, Limits (ambient S) D X Y P ∧ P false = A := by
  constructor
  · exact fun ha => (partner h ha).exists
  rintro ⟨P,hp,rfl⟩
  exact hp.full

#print axioms closed
#print axioms extend
#print axioms names
#print axioms minimal
#print axioms Limits.full
#print axioms partner
#print axioms full_iff

end Graviterra.ScalarSingle
end

end ScalarSingleComplete
