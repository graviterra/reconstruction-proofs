module

public import Mathlib.Order.Zorn
public import Mathlib.Topology.MetricSpace.Cauchy
public import TetraStereo.Gaussian.Part00
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part08

@[expose] public section

section HatExtension

/-!
# Graviterra — exact tuple orbits by positive extension

Here only the forward implication for each test is retained. This permits
a maximal-relation argument without a cardinal bound. The target uses the
coset condition only on the positive fibres actually demanded.
-/

noncomputable section
namespace Graviterra.Hat.Extension

open Set Function Cardinal ScalarFibres ScalarWitness ScalarLift
open scoped Cardinal

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {D : Language}

def Good (M : Model D V κ) (s : Set (V × V)) : Prop :=
  ∀ {I : Type} [Fintype I] (u : I → V × V), (∀ i, u i ∈ s) → ∀ P : D.Pred I,
    Prod.fst ∘ u ∈ M.ev P → Prod.snd ∘ u ∈ M.ev P

variable (M : Model D V κ)

theorem extend_one {s : Set (V × V)} (hs : Good M s) (a : V) :
    ∃ b, Good M (insert (a,b) s) := by
  let x := fun i : s => i.val.1
  let y := fun i : s => i.val.2
  let R := {c : Constraint D s // a ∈ fibre M x c}
  have transfer (t : Finset s) (P : D.Pred ↥t) :
      (fun j : t => x j) ∈ M.ev P → (fun j : t => y j) ∈ M.ev P :=
    hs (fun j : t => j.val.val) (fun j => j.val.property) P
  have hw : a ∈ fibre M x Constraint.wide := by
    simp [fibre,Constraint.wide,M.full]
    exact Set.mem_univ _
  let : Nonempty R := ⟨⟨Constraint.wide,hw⟩⟩
  have feas (i : R) : (fibre M y i.val).Nonempty :=
    (M.drop i.val.P _).mp (transfer i.val.t _ ((M.drop i.val.P _).mpr ⟨a,i.property⟩))
  have cos (i : R) : ∃ L, ∀ b ∈ fibre M y i.val, ∀ v,
      v ∈ fibre M y i.val ↔ v - b ∈ M.sub L :=
    ⟨D.direction i.val.P,fibre_coset M y i.val⟩
  have directed (i j : R) : ∃ k : R, fibre M y k.val ⊆ fibre M y i.val ∩ fibre M y j.val :=
    ⟨⟨i.val.conj j.val,(Constraint.conj_iff M x _ _ _).mpr ⟨i.property,j.property⟩⟩,
      fun _ hv => (Constraint.conj_iff M y _ _ _).mp hv⟩
  obtain ⟨b,hb⟩ := M.compact (fun i : R => fibre M y i.val) feas cos directed
  refine ⟨b,?_⟩
  intro I _ u hu P h
  obtain ⟨t,f,he⟩ := unpack (a,b) u hu
  have px : Prod.fst ∘ u = plug (fun j : t => x j) a ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  have py : Prod.snd ∘ u = plug (fun j : t => y j) b ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  rw [px,← M.pull] at h
  rw [py,← M.pull]
  exact hb ⟨⟨t,D.pull f P⟩,h⟩

lemma finite_piece {Z : Type} {c : Set (Set Z)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    [Fintype I] (u : I → Z) (hu : ∀ i, u i ∈ ⋃₀ c) :
    ∃ s ∈ c, ∀ i, u i ∈ s := by
  classical
  have h (t : Finset I) : ∃ s ∈ c, ∀ i ∈ t, u i ∈ s := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,hne.choose_spec,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨s,hs,ht⟩ := ih
      obtain ⟨r,hr,hi⟩ := mem_sUnion.mp (hu i)
      obtain ⟨k,hk,hsk,hrk⟩ := hc.directedOn s hs r hr
      refine ⟨k,hk,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrk hi
      exact hsk (ht j hj)
  obtain ⟨s,hs,ht⟩ := h Finset.univ
  exact ⟨s,hs,fun i => ht i (Finset.mem_univ i)⟩

theorem maximal {r : Set (V × V)} (hr : Good M r) :
    ∃ s : Set (V × V), r ⊆ s ∧ Good M s ∧ ∀ x, ∃ y, (x,y) ∈ s := by
  have upper (c : Set (Set (V × V))) (h : c ⊆ {s | Good M s})
      (hc : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
      ∃ s ∈ {s | Good M s}, ∀ t ∈ c, t ⊆ s := by
    refine ⟨⋃₀ c,?_,fun t ht => subset_sUnion_of_mem ht⟩
    intro I _ u hu
    obtain ⟨t,ht,hut⟩ := finite_piece hc ne u hu
    exact (show Good M t from h ht) u hut
  obtain ⟨s,hrs,hs,hm⟩ := zorn_subset_nonempty {s | Good M s} upper r hr
  refine ⟨s,hrs,hs,?_⟩
  intro x
  obtain ⟨y,hy⟩ := extend_one M hs x
  exact ⟨y,hm hy (subset_insert _ _) (mem_insert _ _)⟩

variable {K : Type} [Field K] [Module K V]

def Keeps (T : Module.End K V) : Prop :=
  ∀ {J : Type} [Fintype J] (P : D.Pred J) (u : J → V), u ∈ M.ev P → T ∘ u ∈ M.ev P

theorem orbit (L : LinearLanguage M M K) [Fintype I] (x y : I → V)
    (h : ∀ P : D.Pred I, x ∈ M.ev P → y ∈ M.ev P) :
    ∃ T : Module.End K V, Keeps M T ∧ T ∘ x = y := by
  let r := range (fun i => (x i,y i))
  have hr : Good M r := by
    intro J _ u hu P hx
    choose f hf using hu
    have he : u = (fun i => (x i,y i)) ∘ f := (funext hf).symm
    rw [he] at hx ⊢
    exact (M.pull f P y).mp (h _ ((M.pull f P x).mpr hx))
  obtain ⟨s,hrs,hs,ht⟩ := maximal M hr
  choose f hf using ht
  have agree (a b : V) (hab : (a,b) ∈ s) : f a = b := by
    obtain ⟨P,hp,_⟩ := L.scalar 1
    have he := hs (pair (a,f a) (a,b)) (by rintro (_|_); exact hf a; exact hab) P
    rw [hp,hp] at he
    simpa only [one_smul] using! he (one_smul K a)
  have keep {J : Type} [Fintype J] (P : D.Pred J) (u : J → V)
      (hu : u ∈ M.ev P) : f ∘ u ∈ M.ev P :=
    hs (fun j => (u j,f (u j))) (fun j => hf _) P hu
  have add (a b : V) : f (a+b) = f a + f b := by
    obtain ⟨P,hp,_⟩ := L.sum
    exact ((hp _).mp (keep P (plug (pair a b) (a+b)) ((hp _).mpr rfl))).symm
  have smul (q : K) (a : V) : f (q • a) = q • f a := by
    obtain ⟨P,hp,_⟩ := L.scalar q
    exact ((hp _).mp (keep P (pair a (q • a)) ((hp _).mpr rfl))).symm
  let T : Module.End K V := { toFun := f, map_add' := add, map_smul' := smul }
  exact ⟨T,keep,funext fun i => agree _ _ (hrs (mem_range_self i))⟩

#print axioms extend_one
#print axioms maximal
#print axioms orbit

end Graviterra.Hat.Extension

end
end HatExtension

section HatOrbit

/-!
# Graviterra — positive types and the commutant of label preservers

A finite tuple has an exact orbit under simultaneous label-preserving
endomorphisms. A vector realizing no proper unary predicate then recovers
the graph of every map in the commutant from a single input-output pair.
The tests can be a restricted sublanguage of the ambient diagram.
-/

noncomputable section
namespace Graviterra.Hat

open Set Cardinal ScalarTerms ScalarLift

variable {V K I : Type} [AddCommGroup V] [Field K] [Module K V]
  {κ : Cardinal.{0}} {W : ScalarMeets.Space V κ}

def EndPreserves (D : Old V) (T : Module.End K V) : Prop :=
  ∀ {J : Type} [Fintype J] {P : Set (J → V)}, D.has P → ∀ x ∈ P, T ∘ x ∈ P

def hull (D : Old V) (x : I → V) : Set (I → V) :=
  {y | ∀ P, D.has P → x ∈ P → y ∈ P}

def meetsOf (D : Old V) (X : Set (I → V)) : Set (I → V) :=
  {y | ∀ P, D.has P → X ⊆ P → y ∈ P}

def IsGeneric (D : Old V) (a : V) : Prop :=
  ∀ b : V, (fun _ : Unit => b) ∈ hull D (fun _ => a)

def CommutesWith (D : Old V) (K : Type) [Field K] [Module K V] (f : V → V) : Prop :=
  ∀ T : Module.End K V, EndPreserves D T → ∀ x, T (f x) = f (T x)

variable (H : Ambient W) (D : Old V) (hsub : InAmbient H D) (hK : WithLinear D K)

include hsub hK in
theorem end_orbit [Fintype I] (x y : I → V) :
    y ∈ hull D x ↔ ∃ T : Module.End K V, EndPreserves D T ∧ T ∘ x = y := by
  constructor
  · intro hy
    let H' : Ambient W := {
      alg := D
      label := fun h => H.label (hsub h)
      zero := fun h => H.zero (hsub h)
      diff := fun h => H.diff (hsub h) }
    let F := fun _ : Bool => (id : V → V)
    have facts : Facts H' D F := by
      refine ⟨?_,?_,?_⟩
      · intro J _ P hp
        exact hp
      · intro b
        exact D.diag
      intro n P _
      rfl
    let B := paired facts
    let M := ScalarPairs.model B false
    have L : LinearLanguage M M K := by
      have h := ScalarPairs.linear B K (lin K facts hK)
      constructor
      · intro a
        obtain ⟨P,hp,_⟩ := h.scalar a
        exact ⟨P,hp,hp⟩
      obtain ⟨P,hp,_⟩ := h.sum
      exact ⟨P,hp,hp⟩
    have good (P : ScalarPairs.Pred B I) : D.has (M.ev P) :=
      present facts (show term D F P.val from P.property) false
    obtain ⟨T,hT,he⟩ := Extension.orbit M L x y (fun P => hy _ (good P))
    refine ⟨T,?_,he⟩
    intro J _ P hp u hu
    let p : ScalarPairs.Pred B J := ⟨fun _ => P,fun [_] => old D F hp⟩
    exact hT p u hu
  rintro ⟨T,hT,rfl⟩ P hp hx
  exact hT hp x hx

include hsub hK in
theorem generic_graph (a : V) (ha : IsGeneric D a) (f : V → V) :
    CommutesWith D K f ↔ graph f = hull D (pair a (f a)) := by
  constructor
  · intro hc
    apply Set.Subset.antisymm
    · intro u hu
      obtain ⟨T,hT,he⟩ := (end_orbit H D hsub hK _ _).mp (ha (u false))
      have h₀ : T a = u false := congrFun he ()
      have h₁ : T (f a) = u true := (hc T hT a).trans ((congrArg f h₀).trans hu)
      exact (end_orbit H D hsub hK _ _).mpr ⟨T,hT,funext (by rintro (_|_); exact h₀; exact h₁)⟩
    intro u hu
    obtain ⟨T,hT,rfl⟩ := (end_orbit H D hsub hK _ _).mp hu
    exact (hc T hT a).symm
  intro he T hT x
  have hx : pair x (f x) ∈ graph f := rfl
  rw [he] at hx
  have ht : T ∘ pair x (f x) ∈ graph f := by
    rw [he]
    exact fun P hp hu => hT hp _ (hx _ hp hu)
  exact Eq.symm ht

include hsub hK in
theorem commutes_iff_meets (a : V) (ha : IsGeneric D a) (f : V → V) :
    CommutesWith D K f ↔ graph f = meetsOf D (graph f) := by
  constructor
  · intro hc
    apply Set.Subset.antisymm
    · exact fun _ hx _ _ hp => hp hx
    intro u hu
    rw [(generic_graph H D hsub hK a ha f).mp hc]
    exact fun P hp hx => hu _ hp (by
      rw [(generic_graph H D hsub hK a ha f).mp hc]
      exact fun _ hv => hv _ hp hx)
  intro he T hT x
  have hx : pair x (f x) ∈ graph f := rfl
  have ht : T ∘ pair x (f x) ∈ graph f := by
    rw [he]
    exact fun _ hp hs => hT hp _ (hs hx)
  exact Eq.symm ht

#print axioms end_orbit
#print axioms generic_graph
#print axioms commutes_iff_meets

end Graviterra.Hat

end
end HatOrbit

section HatComplete

/-!
# Graviterra — the support metric on the arithmetic model is complete

Every tuple has a least hat support. Rank of this support gives a metric
in each finite arity. A stage diagonal constructs limits by tracking the
supports of differences as well as representatives of the tuples.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {S : System} {I : Type}

theorem hat_sup (P Q : Label S I) :
    hat (P ⊔ Q) = {x | ∃ u ∈ hat P, ∃ v ∈ hat Q, u+v = x} := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    choose g hg k hk he using fun n w =>
      AddSubgroup.mem_sup.mp (show f n w ∈ P n ⊔ Q n from hf n w)
    have e : g + k = f := funext fun n => funext (he n)
    exact ⟨_,⟨g,hg,rfl⟩,_,⟨k,hk,rfl⟩,by rw [← map_add,e]⟩
  rintro ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨f+g,fun n w => AddSubgroup.mem_sup.mpr ⟨_,hf n w,_,hg n w,rfl⟩,map_add _ _ _⟩

lemma cosets_sup {A : Type} [AddCommGroup A] (P Q : AddSubgroup A) :
    (cosets (P ⊔ Q) Q).range = (cosets P Q).range := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨p,hp,q,hq,he⟩ := AddSubgroup.mem_sup.mp z.property
    refine ⟨⟨p,hp⟩,?_⟩
    change QuotientAddGroup.mk' Q p = QuotientAddGroup.mk' Q z.val
    rw [← he,map_add,(show QuotientAddGroup.mk' Q q = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr hq),add_zero]
  rintro ⟨p,rfl⟩
  exact ⟨⟨p,AddSubgroup.mem_sup_left p.property⟩,rfl⟩

variable [Fintype I]

theorem dim_modular (P Q : Label S I) :
    dim (P ⊔ Q) + dim (P ⊓ Q) = dim P + dim Q := by
  apply tendsto_nhds_unique ((dim_tendsto _).add (dim_tendsto _))
  apply ((dim_tendsto _).add (dim_tendsto _)).congr
  intro n
  have he := congrArg (fun U => size (S.V n) ↥(U : AddSubgroup ((I → S.V n) ⧸ Q n)))
    (cosets_sup (P n) (Q n))
  rw [size_cosets,size_cosets,inf_eq_right.mpr le_sup_right] at he
  change size (S.V n) (P n) + size (S.V n) (Q n) =
    size (S.V n) ↥(P n ⊔ Q n) + size (S.V n) ↥(P n ⊓ Q n)
  linarith only [he]

lemma dim_sup_le (P Q : Label S I) : dim (P ⊔ Q) ≤ dim P + dim Q :=
  (le_add_of_nonneg_right (dim_nonneg (P ⊓ Q))).trans_eq (dim_modular _ _)

theorem least_hat (x : I → Space S) :
    ∃ P : Label S I, x ∈ hat P ∧ ∀ Q, x ∈ hat Q → hat P ⊆ hat Q := by
  let A := {P : Label S I // x ∈ hat P}
  obtain ⟨P,hP,_⟩ := all_meets (fun i : A => i.val)
  refine ⟨P,?_,?_⟩
  · rw [hP]
    exact fun i => i.property
  intro Q hQ
  rw [hP]
  exact fun _ h => h ⟨Q,hQ⟩

def support (x : I → Space S) : Label S I := (least_hat x).choose

lemma support_mem (x : I → Space S) : x ∈ hat (support x) := (least_hat x).choose_spec.1

lemma support_le {x : I → Space S} {P : Label S I} (h : x ∈ hat P) :
    hat (support x) ⊆ hat P := (least_hat x).choose_spec.2 P h

lemma support_mono {x : I → Space S} {P : Label S I} (h : x ∈ hat P) :
    dim (support x) ≤ dim P := dim_mono_hat (support_le h)

lemma support_zero (x : I → Space S) : dim (support x) = 0 ↔ x = 0 := by
  have h : hat (⊥ : Label S I) ⊆ hat (support x) := by
    rw [hat_bot]
    exact singleton_subset_iff.mpr (hat_zero _)
  constructor
  · intro hd
    have e : hat (⊥ : Label S I) = hat (support x) := by
      by_contra ne
      exact (dim_strict h ne).ne ((dim_bot _ _).trans hd.symm)
    have hx := support_mem x
    rw [← e,hat_bot] at hx
    exact hx
  rintro rfl
  exact (dim_eq_hat (Subset.antisymm (support_le (hat_zero _)) h)).trans (dim_bot _ _)

lemma support_neg (x : I → Space S) : hat (support (-x)) = hat (support x) := by
  apply Subset.antisymm
  · apply support_le
    simpa only [zero_sub] using hat_sub _ (hat_zero _) (support_mem x)
  apply support_le
  simpa only [zero_sub,neg_neg] using hat_sub _ (hat_zero _) (support_mem (-x))

lemma support_add (x y : I → Space S) :
    dim (support (x+y)) ≤ dim (support x) + dim (support y) := by
  refine (support_mono (P := support x ⊔ support y) ?_).trans (dim_sup_le _ _)
  rw [hat_sup]
  exact ⟨x,support_mem x,y,support_mem y,rfl⟩

@[implicit_reducible] def supportMetric (S : System) (I : Type) [Fintype I] : MetricSpace (I → Space S) where
  dist x y := dim (support (x-y))
  dist_self x := (support_zero _).mpr (sub_self _)
  dist_comm x y := by
    rw [← neg_sub y x]
    exact dim_eq_hat (support_neg _)
  dist_triangle x y z := by
    have h := support_add (x-y) (y-z)
    rwa [sub_add_sub_cancel] at h
  eq_of_dist_eq_zero h := sub_eq_zero.mp ((support_zero _).mp h)

attribute [local instance] supportMetric

theorem support_closed (P : Label S I) : IsClosed (hat P) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply approx_mem
  intro ε hε
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx ε hε
  change dim (support (x-y)) < ε at he
  exact ⟨support (x-y), (sub_le_self _ (dim_nonneg _)).trans_lt he, x-y,
    support_mem _,by rwa [sub_sub_cancel]⟩


/-- At the chosen stage k(n), every earlier difference is witnessed
by a subgroup of small rank and a representative with small residue. -/
theorem support_complete (S : System) (I : Type) [Fintype I] :
    CompleteSpace (I → Space S) := by
  apply Metric.complete_of_convergent_controlled_sequences tol tol_pos
  intro u hu
  choose f hf using fun j => vector_onto S I (u j)
  let P := fun i j => support (u i - u j)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ Finset.range (j+1),
      stage (P i j) n < tol i ∧ cost S (residue (P i j) (f i - f j)) n < tol j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hd : dim (P i j) < tol i := hu i i j le_rfl hij
    have hm : Tiny S (residue (P i j) (f i - f j)) := by
      rw [← mem_hat,map_sub,hf,hf]
      exact support_mem _
    exact ((dim_tendsto _).eventually (gt_mem_nhds hd)).and
      (Tendsto.eventually hm (gt_mem_nhds (tol_pos j)))
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let g : Bundle S I := fun n => f (k n) n
  let Q : ℕ → Label S I := fun i n => P i (k n) n
  have bounds (i) : ∀ᶠ n in along S,
      stage (Q i) n < tol i ∧ cost S (residue (Q i) (f i - g)) n < tol (k n) := by
    filter_upwards [hgood,hk.eventually (eventually_ge_atTop i)] with n hg hn
    exact hg i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have mem (i) : u i - vector S I g ∈ hat (Q i) := by
    rw [← hf i,← map_sub,mem_hat]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tol_zero.comp hk)
    · exact Eventually.of_forall fun _ => size_nonneg _ _
    exact (bounds i).mono fun _ h => h.2.le
  refine ⟨vector S I g,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [tol_zero.eventually (gt_mem_nhds hε)] with i hi
  exact (support_mono (mem i)).trans_lt ((le_of_tendsto (dim_tendsto (Q i))
    ((bounds i).mono fun _ h => h.1.le)).trans_lt hi)

#print axioms hat_sup
#print axioms dim_modular
#print axioms least_hat
#print axioms supportMetric
#print axioms support_closed
#print axioms support_complete

end Graviterra.Hat

end
end HatComplete

section HatBicommutant

/-!
# Graviterra — arithmetic tuple orbits and the commutant

Every arithmetic predicate is generated by one tuple under the endomorphisms
preserving all arithmetic predicates. In a subdiagram D the same tuple generates
the intersection of the D-predicates containing the given predicate.
Consequently the commutant consists precisely of graphs in that intersection
closure. For the full table this means exactly arithmetic graphs.
-/

noncomputable section
namespace Graviterra.Hat

open Set ScalarTerms

variable {S : System} {I : Type} [Fintype I]

theorem generated (P : Label S I) :
    ∃ x ∈ hat P, ∀ Q : Label S I, x ∈ hat Q → hat P ⊆ hat Q := by
  obtain ⟨f,hf,h⟩ := enumerate P
  exact ⟨vector S I f,⟨f,hf,rfl⟩,fun Q hQ => hat_le_of_dim _ _ (cover_inclusion P Q h hQ)⟩

theorem generic_for {D : Old (Space S)} (hsub : InAmbient (ambient S) D) :
    ∃ a, IsGeneric D a := by
  obtain ⟨x,_,hx⟩ := generated (⊤ : Label S Unit)
  refine ⟨x (),?_⟩
  intro b P hp ha
  obtain ⟨Q,rfl⟩ := (show Named P from hsub hp)
  have he := hx Q ha
  rw [hat_top] at he
  exact he (mem_univ _)

theorem named_meetsOf {D : Old (Space S)} (hsub : InAmbient (ambient S) D)
    (X : Set (I → Space S)) : Named (meetsOf D X) := by
  let A := {P : Label S I // D.has (hat P) ∧ X ⊆ hat P}
  obtain ⟨L,hL,_⟩ := all_meets (fun i : A => i.val)
  refine ⟨L,hL.trans ?_⟩
  ext u
  constructor
  · intro hu P hp hs
    obtain ⟨Q,rfl⟩ := (show Named P from hsub hp)
    exact hu ⟨Q,hp,hs⟩
  exact fun hu i => hu _ i.property.1 i.property.2

variable [Module ℚ (Space S)]

theorem restricted_commutant {D : Old (Space S)} (hsub : InAmbient (ambient S) D)
    (hD : WithLinear D ℚ) (f : Space S → Space S) :
    CommutesWith D ℚ f ↔ graph f = meetsOf D (graph f) := by
  obtain ⟨a,ha⟩ := generic_for hsub
  exact commutes_iff_meets (ambient S) D hsub hD a ha f

theorem restricted_orbit {D : Old (Space S)} (hsub : InAmbient (ambient S) D)
    (hD : WithLinear D ℚ) {P : Set (I → Space S)} (hp : Named P) :
    ∃ x ∈ P, ∀ y, y ∈ meetsOf D P ↔
      ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧ T ∘ x = y := by
  obtain ⟨L,rfl⟩ := hp
  obtain ⟨x,hx,gen⟩ := generated L
  refine ⟨x,hx,fun y => ?_⟩
  rw [← end_orbit (ambient S) D hsub hD]
  constructor
  · intro hy Q hq h
    obtain ⟨M,rfl⟩ := (show Named Q from hsub hq)
    exact hy _ hq (gen M h)
  exact fun hy Q hq hs => hy Q hq (hs hx)

theorem restricted_invariant {D : Old (Space S)} (hsub : InAmbient (ambient S) D)
    (hD : WithLinear D ℚ) {P : Set (I → Space S)} (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), EndPreserves D T → ∀ x ∈ P, T ∘ x ∈ P) ↔
      P = meetsOf D P := by
  constructor
  · intro h
    obtain ⟨x,hx,horb⟩ := restricted_orbit hsub hD hp
    refine Set.Subset.antisymm (fun _ hy _ _ hs => hs hy) ?_
    intro y hy
    obtain ⟨T,hT,rfl⟩ := (horb y).mp hy
    exact h T hT x hx
  intro he T hT x hx
  rw [he]
  exact fun _ h hs => hT h x (hs hx)

theorem support_orbit (x y : I → Space S) :
    y ∈ hat (support x) ↔
      ∃ T : Module.End ℚ (Space S), EndPreserves (table S) T ∧ T ∘ x = y := by
  have hs : InAmbient (ambient S) (table S) := by intro J _ P hp; exact hp
  rw [← end_orbit (ambient S) (table S) hs (linear S)]
  constructor
  · intro hy P hp hx
    obtain ⟨Q,rfl⟩ := (show Named P from hp)
    exact support_le hx hy
  exact fun hy => hy _ (show Named (hat (support x)) from ⟨_,rfl⟩) (support_mem x)

theorem arithmetic_commutant (f : Space S → Space S) :
    CommutesWith (table S) ℚ f ↔ Named (graph f) := by
  have hs : InAmbient (ambient S) (table S) := by intro J _ P hp; exact hp
  constructor
  · intro hc
    rw [(restricted_commutant hs (linear S) f).mp hc]
    exact named_meetsOf hs _
  intro hn T hT x
  have h : T ∘ ScalarLift.pair x (f x) ∈ graph f := hT hn _ rfl
  exact Eq.symm h

#print axioms generated
#print axioms named_meetsOf
#print axioms restricted_commutant
#print axioms restricted_orbit
#print axioms restricted_invariant
#print axioms support_orbit
#print axioms arithmetic_commutant

end Graviterra.Hat

end
end HatBicommutant

section HatRankMetric

/-!
# Graviterra — the complete rank metric on the arithmetic table

The distances of represented subspaces are exactly ultralimits of
finite symmetric rank defects. The table is complete for this metric.
Any family closed under finite intersections and rank limits inherits
all literal meets from the whole table.
-/

noncomputable section
namespace Graviterra.Hat

open Set Filter Function
open scoped Topology

variable {S : System} {I : Type}

def gap (X Y : Set (I → Space S)) : ℝ := rank X + rank Y - 2 * rank (X ∩ Y)

def stageGap (P Q : Label S I) (n : ℕ) : ℝ :=
  stage P n + stage Q n - 2 * stage (P ⊓ Q) n

abbrev Object (S : System) (I : Type) := {X : Set (I → Space S) // Named X}

def object (P : Label S I) : Object S I := ⟨hat P, P, rfl⟩

lemma object_onto (X : Object S I) : ∃ P : Label S I, object P = X := by
  obtain ⟨P,hP⟩ := X.property
  exact ⟨P,Subtype.ext hP⟩

variable [Fintype I]

theorem gap_hat (P Q : Label S I) :
    gap (hat P) (hat Q) = dim P + dim Q - 2 * dim (P ⊓ Q) := by
  rw [gap,← hat_inf,rank_hat,rank_hat,rank_hat]

theorem gap_limit (P Q : Label S I) :
    Tendsto (stageGap P Q) (along S) (𝓝 (gap (hat P) (hat Q))) := by
  rw [gap_hat]
  exact ((dim_tendsto P).add (dim_tendsto Q)).sub
    (tendsto_const_nhds.mul (dim_tendsto (P ⊓ Q)))

lemma gap_zero {X Y : Set (I → Space S)} (hx : Named X) (hy : Named Y) :
    gap X Y = 0 ↔ X = Y := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  constructor
  · intro h
    rw [gap_hat] at h
    have h₁ : dim (P ⊓ Q) ≤ dim P := dim_mono inf_le_left
    have h₂ : dim (P ⊓ Q) ≤ dim Q := dim_mono inf_le_right
    apply Subset.antisymm
    · rw [hat_subset]
      linarith only [h,h₁,h₂]
    rw [hat_subset,inf_comm]
    linarith only [h,h₁,h₂]
  intro h
  rw [h,gap,inter_self]
  ring

lemma gap_triangle {X Y Z : Set (I → Space S)} (hx : Named X) (hy : Named Y)
    (hz : Named Z) : gap X Z ≤ gap X Y + gap Y Z := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  obtain ⟨R,rfl⟩ := hz
  have h := dim_modular (P ⊓ Q) (Q ⊓ R)
  have h₁ : dim ((P ⊓ Q) ⊔ (Q ⊓ R)) ≤ dim Q :=
    dim_mono (sup_le inf_le_right inf_le_left)
  have h₂ : dim ((P ⊓ Q) ⊓ (Q ⊓ R)) ≤ dim (P ⊓ R) :=
    dim_mono (inf_le_inf (inf_le_left) (inf_le_right))
  rw [gap_hat,gap_hat,gap_hat]
  linarith only [h,h₁,h₂]

@[implicit_reducible] def rankMetric (S : System) (I : Type) [Fintype I] : MetricSpace (Object S I) where
  dist X Y := gap X.val Y.val
  dist_self X := (gap_zero X.property X.property).mpr rfl
  dist_comm X Y := by unfold gap; rw [inter_comm,add_comm]
  dist_triangle X Y Z := gap_triangle X.property Y.property Z.property
  eq_of_dist_eq_zero {X Y} h := Subtype.ext ((gap_zero X.property Y.property).mp h)

attribute [local instance] rankMetric

theorem rank_complete (S : System) (I : Type) [Fintype I] : CompleteSpace (Object S I) := by
  apply Metric.complete_of_convergent_controlled_sequences tol tol_pos
  intro u hu
  choose P hp using fun j => object_onto (u j)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ Finset.range (j+1),
      stageGap (P i) (P j) n < tol i := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have h := hu i i j le_rfl (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [← hp,← hp] at h
    exact (gap_limit _ _).eventually (gt_mem_nhds h)
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let L : Label S I := fun n => P (k n) n
  have near (i) : gap (hat (P i)) (hat L) ≤ tol i := by
    apply le_of_tendsto (gap_limit _ _)
    filter_upwards [hgood,hk.eventually (eventually_ge_atTop i)] with n hh hn
    exact (hh i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).le
  refine ⟨object L,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [tol_zero.eventually (gt_mem_nhds hε)] with i hi
  rw [← hp]
  exact (near i).trans_lt hi


/-- A rank-closed subdiagram, with the finite-arity sort fixed. -/
def RankClosed (D : Set (Set (I → Space S))) : Prop :=
  ∀ L : Label S I, (∀ ε : ℝ, 0 < ε → ∃ P : Label S I,
    hat P ∈ D ∧ gap (hat P) (hat L) < ε) → hat L ∈ D

lemma closed_rank {D : Set (Set (I → Space S))}
    (h : IsClosed {X : Object S I | X.val ∈ D}) : RankClosed D := by
  intro L hl
  have hm : object L ∈ closure {X : Object S I | X.val ∈ D} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨P,hp,he⟩ := hl ε hε
    exact ⟨object P,hp,by rw [dist_comm]; exact he⟩
  rw [h.closure_eq] at hm
  exact hm

theorem closed_meet {J : Type} {D : Set (Set (I → Space S))}
    (h : RankClosed D) (X : J → Set (I → Space S)) (hx : ∀ i, Named (X i))
    (hf : ∀ t : Finset J, {v | ∀ i ∈ t, v ∈ X i} ∈ D) :
    {v | ∀ i, v ∈ X i} ∈ D := by
  choose P hp using hx
  obtain ⟨L,hL,hb⟩ := all_meets P
  obtain ⟨b,s,_,hl,hs,_⟩ := near_inf P
  have he : {v | ∀ i, v ∈ X i} = hat L := by rw [hL]; simp only [hp]
  rw [he]
  apply h
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  have hle : hat L ⊆ hat ((s j).inf P) := by
    rw [hL,hat_finite]
    exact fun _ hu i _ => hu i
  refine ⟨(s j).inf P,?_,?_⟩
  · rw [hat_finite]
    simp only [hp]
    exact hf (s j)
  rw [gap,inter_eq_self_of_subset_right hle,rank_hat,rank_hat]
  linarith only [hb b hl,hs j,show tol j < ε from hj]

#print axioms gap_limit
#print axioms rankMetric
#print axioms rank_complete
#print axioms closed_rank
#print axioms closed_meet

end Graviterra.Hat

end
end HatRankMetric

section ScalarReconstruction

/-!
# Graviterra — reconstructing a closed subdiagram by endomorphisms

Take an arbitrary rank-closed rational subdiagram of the arithmetic
space. Every tuple has a least old support and its orbit is exactly
that support. Among arithmetic labels the invariant predicates are
precisely the old labels. Without any regularity condition on a map
the commutant of the preservers is exactly the old graph algebra.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Set Function Hat ScalarTerms ScalarTable ScalarGenerated
variable {S : Hat.System} {D : Old (Space S)} {I J : Type} [Fintype I]

lemma caps (X : J → Set (I → Space S)) (h : ∀ j, D.has (X j))
    (s : Finset J) : D.has {v | ∀ j ∈ s, v ∈ X j} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.full (I := I)
  | @insert i t _ ih =>
    have e : {v | ∀ j ∈ insert i t, v ∈ X j} = X i ∩ {v | ∀ j ∈ t, v ∈ X j} := by
      ext
      simp
    rw [e]
    exact D.cap (h i) ih

variable (inc : InAmbient (ambient S) D) (cl : Closed (ambient S) D)
include inc cl

theorem intersection (X : J → Set (I → Space S)) (h : ∀ j, D.has (X j)) :
    D.has {v | ∀ j, v ∈ X j} := by
  apply closed_meet (D := {P | D.has P}) _ X (fun j => inc (h j)) (caps X h)
  intro L approx
  apply cl ⟨L,rfl⟩
  intro ε hε
  obtain ⟨P,hp,d⟩ := approx ε hε
  exact ⟨hat P,hp,(dist_symm _ _ _).trans_lt d⟩

theorem least (X : Set (I → Space S)) : D.has (meetsOf D X) := by
  let C := {P : Set (I → Space S) // D.has P ∧ X ⊆ P}
  have eq : meetsOf D X = {v | ∀ p : C, v ∈ p.val} := by
    ext v
    exact ⟨fun h p => h _ p.property.1 p.property.2,
      fun h P hp hs => h ⟨P,hp,hs⟩⟩
  rw [eq]
  exact intersection inc cl _ (fun p => p.property.1)

theorem equals_least (X : Set (I → Space S)) : X = meetsOf D X ↔ D.has X := by
  constructor
  · exact fun e => e.symm ▸ least inc cl X
  intro h
  exact Subset.antisymm (fun _ hx _ _ hs => hs hx) (fun _ hx => hx X h (Subset.refl _))

theorem tuple_label (x : I → Space S) : D.has (hull D x) := by
  have eq : hull D x = meetsOf D {x} := by
    ext
    simp only [hull,meetsOf,mem_ofPred_eq,singleton_subset_iff]
  rw [eq]
  exact least inc cl _

variable [Module ℚ (Space S)] (lin : WithLinear D ℚ)
include lin

theorem orbit (x : I → Space S) :
    D.has {y | ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧ T ∘ x = y} := by
  have e : {y | ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧ T ∘ x = y} = hull D x := by
    ext y
    exact (end_orbit _ D inc lin _ _).symm
  rw [e]
  exact tuple_label inc cl _

theorem invariant {P : Set (I → Space S)} (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), EndPreserves D T → ∀ x ∈ P, T ∘ x ∈ P) ↔ D.has P :=
  (restricted_invariant inc lin hp).trans (equals_least inc cl _)

theorem commutant (Y : Space S → Space S) :
    CommutesWith D ℚ Y ↔ D.has (ScalarTerms.graph Y) :=
  (restricted_commutant inc lin Y).trans (equals_least inc cl _)

#print axioms intersection
#print axioms least
#print axioms orbit
#print axioms invariant
#print axioms commutant

end Graviterra.Reconstruction
end

end ScalarReconstruction

section ScalarAscending

/-!
# Graviterra — monotone convergence inside an old diagram

An increasing sequence of old predicates of fixed finite arity is
Cauchy for the arithmetic rank metric. Its actual limit is an old
predicate whenever the selected diagram is closed in that metric.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function Filter ScalarTable ScalarTerms Hat
open scoped Topology
attribute [local instance] Hat.rankMetric

variable {S : Hat.System} {I : Type} [Fintype I] {D : Old (Space S)}
  {P : ℕ → Set (I → Space S)}

def Converges (S : Hat.System) (P : ℕ → Set (I → Space S)) (X : Set (I → Space S)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, gap X (P n) < ε

theorem ascending (inc : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (h : ∀ j, D.has (P j)) (mono : Monotone P) :
    ∃ X, D.has X ∧ Converges S P X := by
  let X : ℕ → Object S I := fun n => ⟨P n,inc (h n)⟩
  let r : ℕ → ℝ := fun n => rank (P n)
  have bdd : BddAbove (range r) := by
    refine ⟨(Fintype.card I : ℝ),?_⟩
    rintro _ ⟨i,rfl⟩
    exact bound (ranks S) (inc (h i))
  have cauchy : CauchySeq X := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup (show (⨆ i, r i) - ε < ⨆ i, r i from
      sub_lt_self _ hε)
    refine ⟨N,fun n hn => ?_⟩
    change rank (P n) + rank (P N) - 2 * rank (P n ∩ P N) < ε
    rw [inter_eq_self_of_subset_right (mono hn)]
    change r n + r N - 2 * r N < ε
    linarith only [le_ciSup bdd n,hN]
  let _ := rank_complete S I
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete cauchy
  have hl : Converges S P Y.val := by
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hy) ε hε] with n hn
    rw [dist_comm] at hn
    exact hn
  refine ⟨_,cl Y.property ?_,hl⟩
  intro ε hε
  obtain ⟨n,hn⟩ := (hl ε hε).exists
  exact ⟨P n,h n,hn⟩

theorem identified {X Y : Set (I → Space S)} (hx : Named X) (hy : Named Y)
    (hp : ∀ i, Named (P i)) (p : Converges S P X) (q : Converges S P Y) : X = Y := by
  apply dist_zero (ranks S) hx hy
  by_contra! pos
  obtain ⟨n,hx',hy'⟩ := ((p _ (half_pos pos)).and (q _ (half_pos pos))).exists
  have t := gap_triangle hx (hp n) hy
  have s : gap (P n) Y = gap Y (P n) := dist_symm (ranked S) _ _
  rw [s] at t
  change gap X (P n) < gap X Y / 2 at hx'
  change gap Y (P n) < gap X Y / 2 at hy'
  linarith only [t,hx',hy']

omit [Fintype I] in
theorem Converges.succ {X : Set (I → Space S)} (p : Converges S P X) :
    Converges S (fun n => P (n+1)) X :=
  fun ε hε => (tendsto_add_atTop_nat 1).eventually (p ε hε)

#print axioms ascending
#print axioms identified
#print axioms Converges.succ

end Graviterra.ScalarChain
end

end ScalarAscending

section ScalarReach

/-!
# Graviterra — the chain of outputs reachable from zero

At every finite step of an old linear relation, the possible outputs
are unchanged when subtracting the value of any old-preserving map
at the input. The correction is supplied by the preceding step.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function ScalarMeets ScalarTerms ScalarTable
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} [Fintype I] [Fintype J] {P : Set (I → V)}
  {X : V →+ V} {Y Z : Set (J → V)}
  (i o : J → I)

def restrictInput (P : Set (I → V)) (i : J → I) (Z : Set (J → V)) :=
  P ∩ (select i ⁻¹' Z)

def reach (P : Set (I → V)) (i o : J → I) : ℕ → Set (J → V)
  | 0 => {0}
  | n+1 => select o '' restrictInput P i (reach P i o n)

omit [Fintype I] [Fintype J] in
theorem reach_succ (P : Set (I → V)) (i o : J → I) (n : ℕ) :
    reach P i o (n+1) = select o '' restrictInput P i (reach P i o n) := rfl

omit [Fintype I] [Fintype J] in
theorem restrict_mono (h : Y ⊆ Z) : restrictInput P i Y ⊆ restrictInput P i Z :=
  fun _ hv => ⟨hv.1,h hv.2⟩

theorem restrict_has (hp : D.has P) (hz : D.has Z) : D.has (restrictInput P i Z) :=
  D.cap hp (D.pull i hz)

theorem reach_has (hp : D.has P) (n : ℕ) : D.has (reach P i o n) := by
  induction n with
  | zero => exact bot_has D
  | succ n ih => exact ScalarMatrixRules.map_image (select_has D o) (restrict_has i hp ih)

omit [Fintype I] [Fintype J] in
theorem reach_mono (h : (0 : I → V) ∈ P) : Monotone (reach P i o) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact singleton_subset_iff.mpr ⟨0,⟨h,rfl⟩,rfl⟩
  | succ n ih => exact image_mono (restrict_mono i ih)

omit [Fintype I] [Fintype J] in
theorem residual_eq (X : V →+ V) (v : I → V) :
    residual i o X v = select o v - X ∘ select i v := rfl

variable (hd : InAmbient H D) (hp : D.has P) (hx : Preserves D X)
include hd hp hx

theorem step_image (n : ℕ) :
    residual i o X '' restrictInput P i (reach P i o n) = reach P i o (n+1) := by
  have mon (j) : reach P i o j ⊆ reach P i o (j+1) :=
    reach_mono i o (H.zero (hd hp)) (Nat.le_succ j)
  have step (j) := reach_has i o hp j
  have inner (j) : reach P i o j ⊆ residual i o X '' restrictInput P i (reach P i o j) →
      reach P i o (j+1) ⊆ residual i o X '' restrictInput P i (reach P i o j) := by
    rintro ih _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,eq⟩ := ih (hx (step j) (select i v) hv.2)
    have h := hd (restrict_has i hp (step j))
    refine ⟨v+w,?_,?_⟩
    · simpa only [zero_sub,sub_neg_eq_add] using H.diff h hv (H.diff h (H.zero h) hw)
    rw [map_add,eq,residual_eq,sub_add_cancel]
  have incl (j) : reach P i o j ⊆ residual i o X '' restrictInput P i (reach P i o j) := by
    induction j with
    | zero =>
      exact singleton_subset_iff.mpr ⟨0,H.zero (hd (restrict_has i hp (step 0))),
        (residual i o X).map_zero⟩
    | succ j ih => exact (inner j ih).trans (image_mono (restrict_mono i (mon j)))
  apply Subset.antisymm _ (inner n (incl n))
  rintro _ ⟨v,hv,rfl⟩
  rw [residual_eq]
  exact H.diff (hd (step (n+1))) ⟨v,hv,rfl⟩ (mon n (hx (step n) _ hv.2))

#print axioms reach_has
#print axioms reach_mono
#print axioms step_image

end Graviterra.ScalarChain
end

end ScalarReach

section ScalarReachLimit

/-!
# Graviterra — the limiting reachable quotient

Both the original relation and every admissible residual have exactly
the same output on the limiting reachable domain. The quotient is an
old label, independent of the candidate operator.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function Filter ScalarTerms ScalarTable Hat
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J] {D : Old (Space S)}
  {P : Set (I → Space S)} {Z : Set (J → Space S)}
  {X : Space S →+ Space S} (i o : J → I)
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hp : D.has P)

theorem graph_residual (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    (ambient S).alg.has (plot (residual i o X)) :=
  minus_has (ranks S) (select_has (ambient S).alg o) (map_has hx i)

include hd hp

theorem limit_range {L : (I → Space S) → (J → Space S)}
    (hL : (ambient S).alg.has (plot L)) (hz : D.has Z)
    (conv : Converges S (reach P i o) Z)
    (step : ∀ n, L '' restrictInput P i (reach P i o n) = reach P i o (n+1)) :
    L '' restrictInput P i Z = Z := by
  have named (n) := hd (reach_has i o hp n)
  refine identified (image_has hL (restrict_has i (hd hp) (hd hz))) (hd hz)
    (fun n => named (n+1)) ?_ conv.succ
  intro ε hε
  filter_upwards [conv ε hε] with n hn
  rw [← step n]
  apply (image_dist (ranks S) hL (restrict_has i (hd hp) (hd hz))
    (restrict_has i (hd hp) (named n))).trans_lt
  unfold restrictInput
  rw [inter_comm P,inter_comm P]
  have sel := select_has (ambient S).alg i
  apply (inter_dist (ranks S) (pre_has sel (hd hz)) (pre_has sel (named n)) (hd hp)).trans_lt
  exact (pre_dist (ranks S) sel (hd hz) (named n)).trans_lt hn

include cl

theorem canonical :
    ∃ Z : Set (J → Space S), D.has Z ∧
      (∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) →
        Preserves D X → residual i o X '' restrictInput P i Z = Z := by
  obtain ⟨Z,hz,conv⟩ := ascending hd cl (reach_has i o hp) (reach_mono i o
    ((ambient S).zero (hd hp)))
  have r := limit_range i o hd hp (select_has (ambient S).alg o) hz conv (reach_succ _ _ _)
  refine ⟨_,hz,fun v hv h => r.subset ⟨v,⟨hv,h⟩,rfl⟩,?_⟩
  intro X hx keep
  exact limit_range i o hd hp (graph_residual i o hx) hz conv (step_image i o hd hp keep)

#print axioms graph_residual
#print axioms limit_range
#print axioms canonical

end Graviterra.ScalarChain
end

end ScalarReachLimit

section ScalarNested

/-!
# Graviterra — a single rank budget for an arbitrary chain of domains

At every distinct parameter one may choose a different domain, provided
the chosen domains are nested. The sum of their excess nullities is at
most the rank of the input map on any common upper domain. No ambient
field of operators or assumed generic element is needed.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] {P Q W : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}

def excess (S : Space V κ) (A : E → (I → V) →+ (J → V)) (P : Set (I → V)) (a : E) :=
  S.G.d (part (A a) P) - baseline S A P

variable (T : Ranks H) (R : Residual H P A B)

include T R in
lemma excess_nonneg (a : E) : 0 ≤ excess S A P a := by
  apply sub_nonneg.mpr
  apply ciInf_le _ a
  refine ⟨0,?_⟩
  rintro _ ⟨b,rfl⟩
  exact nonneg T (part_has (R.eqns b) R.dom)

include T R in
theorem step [DecidableEq E] {s : Finset E} {a : E} (hna : a ∉ s) (hw : H.alg.has W) (hwP : W ⊆ P)
    (out : ∀ b, b ∉ s → A b '' W = B '' W)
    (inc : ∀ b, A b '' W ⊆ B '' W) :
    ∃ L, H.alg.has L ∧ L ⊆ P ∧
      (∀ b, b ∉ insert a s → A b '' L = B '' L) ∧
      (∀ b, A b '' L ⊆ B '' L) ∧
      S.G.d (B '' W) + excess S A P a ≤ S.G.d (B '' L) := by
  classical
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
  unfold K at h₁
  have : Nonempty E := ⟨a⟩
  unfold excess
  rw [← add_sub_assoc,sub_le_comm]
  apply le_ciInf
  intro c
  have h₂ := nullity T (R.eqns c) hl
  have h₃ := mono T (part_has (R.eqns c) hl) (part_has (R.eqns c) R.dom)
    (fun _ h => ⟨hlp h.1,h.2⟩)
  have h₄ := mono T (image_has (R.eqns c) hl) (image_has R.head hl) (sub c)
  linarith only [h₁,h₂,h₃,h₄]
include T in
theorem nested_accumulate (domains : E → Set (I → V))
    (res : ∀ a, Residual H (domains a) A B) (s : Finset E)
    (chain : ∀ a ∈ s, ∀ b ∈ s, domains a ⊆ domains b ∨ domains b ⊆ domains a)
    (hq : H.alg.has Q) (hupper : ∀ a ∈ s, domains a ⊆ Q) :
    ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ Q ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧ (∀ b, A b '' W ⊆ B '' W) ∧
      (∑ a ∈ s, excess S A (domains a) a) ≤ S.G.d (B '' W) := by
  classical
  induction s using Finset.strongInductionOn generalizing Q with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image s (fun a => S.G.d (domains a)) he
      have upper (b) (hb : b ∈ s.erase a) : domains b ⊆ domains a := by
        have h := Finset.mem_of_mem_erase hb
        rcases chain b h a ha with hba|hab
        · exact hba
        by_cases e : domains a = domains b
        · exact e.symm.subset
        exact ((T.strict (res a).dom (res b).dom hab e).not_ge (hm b h)).elim
      obtain ⟨W,hw,wp,out,inc,cost⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun b hb c hc => chain b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc))
        (res a).dom upper
      obtain ⟨L,hl,lq,oth,less,add⟩ := step T (res a) (Finset.notMem_erase a s) hw wp out inc
      rw [Finset.insert_erase ha] at oth
      refine ⟨_,hl,lq.trans (hupper a ha),oth,less,?_⟩
      rw [← Finset.sum_erase_add _ _ ha]
      exact (add_le_add_left cost _).trans add
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero hq),
      fun _ _ => by rw [zero_map,zero_map],fun _ => by rw [zero_map,zero_map],?_⟩
    rw [Finset.sum_empty,zero_map,T.empty]
include T in
theorem nested_budget (domains : E → Set (I → V))
    (res : ∀ a, Residual H (domains a) A B) (s : Finset E)
    (chain : ∀ a ∈ s, ∀ b ∈ s, domains a ⊆ domains b ∨ domains b ⊆ domains a)
    (hq : H.alg.has Q) (hupper : ∀ a ∈ s, domains a ⊆ Q)
    (head : H.alg.has (plot B)) :
    (∑ a ∈ s, excess S A (domains a) a) ≤ S.G.d (B '' Q) := by
  obtain ⟨_,hw,hwq,_,_,cost⟩ := nested_accumulate T domains res s chain hq hupper
  exact cost.trans (mono T (image_has head hw) (image_has head hq) (image_mono hwq))

#print axioms step
#print axioms nested_accumulate
#print axioms nested_budget

end Graviterra.ScalarTable
end

end ScalarNested
