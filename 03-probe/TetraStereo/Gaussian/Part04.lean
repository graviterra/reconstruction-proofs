module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Ordinal.Basic
public import TetraStereo.Gaussian.Part00
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part03

@[expose] public section

section HatReadout

/-!
# Graviterra — continuum many independent readouts

Read one position of the stage input. Positions encode longer and longer
binary prefixes, so every fixed finite list of distinct paths is eventually
assigned distinct positions. A retraction to a stage subgroup gives a
simultaneously surjective list for every finite product of that subgroup.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Function Set Cardinal
open scoped Cardinal Topology

variable {S : System} {J : Type}

abbrev Path := ℕ → Bool

lemma card_path : #Path = 𝔠 := by
  rw [show Path = (ℕ → Bool) from rfl,mk_arrow,mk_nat,mk_bool,lift_id,lift_id,two_power_aleph0]

def code (n : ℕ) : (Fin (Nat.log 2 (n + 1)) → Bool) ↪ Fin (n + 1) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)))

def place (n : ℕ) (p : Path) : Fin (n + 1) := code n (fun i => p i)

lemma separate (p q : Path) (h : p ≠ q) :
    ∀ᶠ n in atTop, place n p ≠ place n q := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_ge_atTop (2^(k+1))] with n hn he
  let i : Fin (Nat.log 2 (n+1)) :=
    ⟨k,Nat.le_log_of_pow_le one_lt_two (Nat.le_succ_of_le hn)⟩
  exact hk (congrFun ((code n).injective he) i)

lemma separate_family [Fintype J] (p : J → Path) (hp : Injective p) :
    ∀ᶠ n in atTop, Injective (place n ∘ p) := by
  have h : ∀ᶠ n in atTop, ∀ i j : J, place n (p i) = place n (p j) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    exact (separate _ _ (hp.ne he)).mono fun _ h' he' => (h' he').elim
  exact h.mono fun _ h _ _ => h _ _

open scoped Classical in
def rawRead (P : Label S Unit) (p : Path) : Raw S := fun n w =>
  if (fun _ : Unit => w (place n p)) ∈ P n then w (place n p) else 0

lemma rawRead_mem (P : Label S Unit) (p : Path) (n) (w : Ω S n) :
    (fun _ => rawRead P p n w) ∈ P n := by
  unfold rawRead
  split_ifs
  · assumption
  exact (P n).zero_mem

lemma read_mem (P : Label S Unit) (p : Path) : realize S (rawRead P p) ∈ un P :=
  ⟨fun n w _ => rawRead P p n w,rawRead_mem P p,rfl⟩

def reads (P : Label S Unit) (p : J → Path) : Bundle S J := fun n w j => rawRead P (p j) n w

theorem read_cover [Fintype J] (P : Label S Unit) (p : J → Path) (hp : Injective p) :
    ∀ᶠ n in along S, range (reads P p n) = (productLabel (fun _ : J => P) n : Set _) := by
  apply Eventually.filter_mono S.cofinal
  filter_upwards [separate_family p hp] with n h
  ext y
  constructor
  · rintro ⟨w,rfl⟩ j
    exact rawRead_mem P _ _ _
  intro hy
  let w := extend (place n ∘ p) y 0
  refine ⟨w,funext fun j => ?_⟩
  have hw : w (place n (p j)) = y j := h.extend_apply ..
  change rawRead P (p j) n w = y j
  have hm : (fun _ : Unit => w (place n (p j))) ∈ P n := by rw [hw]; exact hy j
  rw [rawRead,ite_eq_left hm,hw]

theorem read_rich (P : Label S Unit) {J : Type} [Fintype J] (p : J → Path)
    (hp : Injective p) (Q : Label S J)
    (h : (fun j => realize S (rawRead P (p j))) ∈ hat Q) :
    {v | ∀ j, v j ∈ un P} ⊆ hat Q := by
  rw [← hat_product (fun _ : J => P)]
  exact hat_le_of_dim _ _ (cover_inclusion _ _ (read_cover P p hp) h)

theorem card_upper (S : System) : #(Space S) ≤ 𝔠 := by
  classical
  let c : Raw S → ℕ → ℕ := fun f n => (Fintype.equivFin (Ω S n → S.V n) (f n)).val
  have hc : Injective c := by
    intro f g h
    exact funext fun n => (Fintype.equivFin _).injective (Fin.ext (congrFun h n))
  refine (mk_le_of_surjective (onto S)).trans ((mk_le_of_injective hc).trans_eq ?_)
  rw [mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]

/-- Rank zero is equivalent to a literally trivial hat. -/
lemma hat_bot (S : System) (I : Type) : hat (⊥ : Label S I) = {0} := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    have he : f = 0 := funext fun n => funext fun w => hf n w
    rw [he,map_zero]
    exact mem_singleton _
  rintro rfl
  exact hat_zero _

lemma dim_bot (S : System) (I : Type) : dim (⊥ : Label S I) = 0 := by
  have he : stage (⊥ : Label S I) = fun _ => (0 : ℝ) := by
    funext n
    change size (S.V n) ↥(⊥ : AddSubgroup (I → S.V n)) = 0
    simp [size]
  rw [dim,he]
  exact Tendsto.limUnder_eq tendsto_const_nhds

lemma dim_top (S : System) (I : Type) [Fintype I] :
    dim (⊤ : Label S I) = Fintype.card I := by
  have he : stage (⊤ : Label S I) = fun _ => (Fintype.card I : ℝ) := by
    funext n
    change size (S.V n) ↥(⊤ : AddSubgroup (I → S.V n)) = _
    exact (size_congr _ (AddSubgroup.topEquiv : (⊤ : AddSubgroup (I → S.V n)) ≃+
      (I → S.V n)).toEquiv).trans (size_power _ _)
  rw [dim,he]
  exact Tendsto.limUnder_eq tendsto_const_nhds

lemma un_zero_iff (P : Label S Unit) : un P = {0} ↔ dim P = 0 := by
  have hb : un (⊥ : Label S Unit) = {0} := by
    unfold un
    rw [hat_bot]
    ext v
    simp [funext_iff]
  rw [← hb,← dim_bot S Unit]
  constructor
  · intro he
    rw [← weight_un,← weight_un,he]
  intro he
  apply Set.Subset.antisymm
  · have hh : hat P ⊆ hat (⊥ : Label S Unit) := by rw [hat_subset,inf_bot_eq]; exact he
    exact fun _ hx => hh hx
  rw [hb]
  exact singleton_subset_iff.mpr (hat_zero _)



lemma read_injective (P : Label S Unit) (h : un P ≠ {0}) :
    Injective (fun p => realize S (rawRead P p)) := by
  intro p q he
  by_contra hpq
  let f : Bool → Path := fun j => cond j p q
  have hf : Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f,hpq,Ne.symm hpq]
  let a : Bool → Unit := fun _ => ()
  let D := push (reindex S a) (⊤ : Label S Unit)
  have hd : hat D = (fun x => x ∘ a) '' univ := by
    unfold D
    rw [hat_push _ (reindex_ok S a),hat_top]
  have hh : (fun j => realize S (rawRead P (f j))) ∈ hat D := by
    rw [hd]
    refine ⟨fun _ => realize S (rawRead P p),mem_univ _,funext ?_⟩
    intro j
    cases j
    · exact he
    rfl
  have hall := read_rich P f hf D hh
  rw [hd] at hall
  apply h
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (show 0 ∈ un P from hat_zero P))
  intro x hx
  let y : Bool → Space S := fun j => cond j x 0
  have hy : ∀ j, y j ∈ un P := by
    intro j
    cases j
    · exact hat_zero _
    exact hx
  obtain ⟨z,_,hz⟩ := hall hy
  exact (congrFun hz true).symm.trans (congrFun hz false)

theorem card_un (P : Label S Unit) (h : un P ≠ {0}) : #(un P) = 𝔠 := by
  let c : Path → un P := fun p => ⟨_,read_mem P p⟩
  have hc : Injective c := fun _ _ he => read_injective P h (congrArg Subtype.val he)
  exact le_antisymm ((mk_le_of_injective (Subtype.val_injective (p := (· ∈ un P)))).trans
    (card_upper _)) (card_path.symm.trans_le (mk_le_of_injective hc))

theorem card_space (S : System) : #(Space S) = 𝔠 := by
  have h : un (⊤ : Label S Unit) ≠ {0} := by
    rw [Ne, un_zero_iff, dim_top]
    simp
  exact le_antisymm (card_upper _) (card_path.symm.trans_le (mk_le_of_injective
    (read_injective _ h)))

#print axioms separate_family
#print axioms read_cover
#print axioms read_rich
#print axioms card_un
#print axioms card_space

end Graviterra.Hat

end
end HatReadout

section HatCompact

/-!
# Graviterra — literal intersections and compactness for arithmetic hats

A diagonal choice at the finite stages handles a sequence of demands.
Rank then transfers the result to families of any size, without assuming
saturation of the ultrafilter or complementability of the arithmetic labels.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {S : System} {I J : Type}

def tol (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma tol_zero : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma tol_pos (j : ℕ) : 0 < tol j := Nat.one_div_pos_of_nat

theorem diagonal (S : System) {p : ℕ → ℕ → Prop}
    (hp : ∀ j, ∀ᶠ n in along S, p j n) :
    ∃ k : ℕ → ℕ, Tendsto k (along S) atTop ∧ ∀ᶠ n in along S, p (k n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => p j n) n, tendsto_atTop.2 ?_, ?_⟩
  · intro j
    exact ((hp j).and ((eventually_ge_atTop j).filter_mono S.cofinal)).mono
      (fun _ h => Nat.le_findGreatest h.2 h.1)
  exact (hp 0).mono fun n h => Nat.findGreatest_spec (P := fun j => p j n) (Nat.zero_le n) h

variable [Fintype I]

/-- Change the representative at a negligible cost, then squeeze by defects. -/
theorem approx_mem (Q : Label S I) (x : I → Space S)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P : Label S I, dim P - dim (P ⊓ Q) < ε ∧
      ∃ y ∈ hat P, x-y ∈ hat Q) : x ∈ hat Q := by
  obtain ⟨f,rfl⟩ := vector_onto S I x
  apply (mem_hat Q f).mpr
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (size_nonneg _ _),?_⟩
  intro ε hε
  obtain ⟨P,hP,_,⟨g,hg,rfl⟩,hx⟩ := h ε hε
  rw [← map_sub, mem_hat] at hx
  have ht := Tendsto.add hx ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q)))
  rw [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hP)] with n hn
  refine lt_of_le_of_lt ?_ hn
  have pair : cost S (residue Q f) n ≤ cost S (residue Q (f-g)) n + cost S (residue Q g) n := by
    apply size_pair
    intro a b ha hb
    have he (w) : residue Q f n w = residue Q (f-g) n w + residue Q g n w := by
      change QuotientAddGroup.mk' (Q n) (f n w) =
        QuotientAddGroup.mk' (Q n) (f n w - g n w) + QuotientAddGroup.mk' (Q n) (g n w)
      rw [map_sub, sub_add_cancel]
    rw [he a,he b,ha,hb]
  exact pair.trans (add_le_add le_rfl (cost_upper Q n (hg n)))

lemma hat_finite (P : J → Label S I) (s : Finset J) :
    hat (s.inf P) = {x | ∀ i ∈ s, x ∈ hat (P i)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hat_top]
  | insert i s _ ih => rw [Finset.inf_insert, hat_inf, ih]; ext; simp

lemma near_inf (P : J → Label S I) :
    ∃ b : ℝ, ∃ s : ℕ → Finset J, Monotone s ∧
      (∀ t : Finset J, b ≤ dim (t.inf P)) ∧
      (∀ j, dim ((s j).inf P) < b + tol j) ∧
      (∀ a : ℝ, (∀ t : Finset J, a ≤ dim (t.inf P)) → a ≤ b) := by
  classical
  let f := fun t : Finset J => dim (t.inf P)
  let b := ⨅ t, f t
  have hb : BddBelow (range f) := ⟨0,by rintro _ ⟨_,rfl⟩; exact dim_nonneg _⟩
  choose t ht using fun j => exists_lt_of_ciInf_lt (f := f)
    (show b < b + tol j from lt_add_of_pos_right b (tol_pos j))
  let s := fun j => (Finset.range (j+1)).biUnion t
  refine ⟨b,s,?_,fun t => ciInf_le hb t,?_,fun a ha => le_ciInf ha⟩
  · intro i j hij x hx
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.range_mono (Nat.add_le_add_right hij 1) hk,hx⟩
  intro j
  refine lt_of_le_of_lt (dim_mono ?_) (ht j)
  exact Finset.le_inf fun i hi => Finset.inf_le
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self j),hi⟩)

lemma hat_mono_eventually {P Q : Label S I}
    (h : ∀ᶠ n in along S, P n ≤ Q n) : hat P ⊆ hat Q := by
  rw [hat_subset]
  exact tendsto_nhds_unique (dim_tendsto P)
    ((dim_tendsto (P ⊓ Q)).congr' (h.mono fun n hn => by
      change size _ ↥(P n ⊓ Q n) = _
      rw [inf_eq_left.mpr hn]
      rfl))


/-- Literal intersection, with its dimension equal to the infimum of
the dimensions of the finite subintersections. -/
theorem all_meets (P : J → Label S I) :
    ∃ L : Label S I, hat L = {x | ∀ i, x ∈ hat (P i)} ∧
      ∀ a : ℝ, (∀ t : Finset J, a ≤ dim (t.inf P)) → a ≤ dim L := by
  classical
  obtain ⟨b,s,hs,hb,ht,hmax⟩ := near_inf P
  let D := fun j => (s j).inf P
  have good (j) : ∀ᶠ n in along S, b - tol j ≤ stage (D j) n :=
    ((dim_tendsto (D j)).eventually (lt_mem_nhds
      ((sub_lt_self b (tol_pos j)).trans_le (hb (s j))))).mono fun _ h => le_of_lt h
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let L : Label S I := fun n => D (k n) n
  have hlow : b ≤ dim L := by
    have hle := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := b) |>.sub (tol_zero.comp hk)) (dim_tendsto L) hgood
    rwa [sub_zero] at hle
  have below (j) : hat L ⊆ hat (D j) := by
    apply hat_mono_eventually
    filter_upwards [hk.eventually (eventually_ge_atTop j)] with n hn
    exact (show D (k n) ≤ D j from Finset.le_inf fun i hi => Finset.inf_le (hs hn hi)) n
  refine ⟨L,?_,fun a ha => (hmax a ha).trans hlow⟩
  ext x
  change x ∈ hat L ↔ ∀ i, x ∈ hat (P i)
  constructor
  · intro hx i
    apply approx_mem
    intro ε hε
    obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
    have hor := hb (insert i (s j))
    rw [Finset.inf_insert,inf_comm] at hor
    refine ⟨D j,?_,x,below j hx,by rw [sub_self]; exact hat_zero _⟩
    change dim ((s j).inf P) - _ < ε
    exact sub_lt_iff_lt_add'.mpr ((ht j).trans_le (add_le_add hor (le_of_lt hj)))
  intro hx
  apply approx_mem
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  have hdim := (hat_subset _ _).mp (below j)
  refine ⟨D j,?_,x,?_,by rw [sub_self]; exact hat_zero _⟩
  · rw [inf_comm,← hdim]
    exact sub_lt_iff_lt_add'.mpr ((ht j).trans_le (add_le_add hlow (le_of_lt hj)))
  rw [show D j = (s j).inf P from rfl,hat_finite]
  exact fun i _ => hx i

/-- Every family of translated hats in a fixed finite arity having the finite
intersection property is simultaneously solvable on the function quotient. -/
theorem compact_cosets (P : J → Label S I) (x : J → I → Space S)
    (h : ∀ t : Finset J, ∃ y, ∀ i ∈ t, y - x i ∈ hat (P i)) :
    ∃ y, ∀ i, y - x i ∈ hat (P i) := by
  classical
  obtain ⟨b,s,hs,hb,ht,_⟩ := near_inf P
  choose z hz using fun j => h (s j)
  choose f hf using fun j => vector_onto S I (z j)
  choose g hg using fun i => vector_onto S I (x i)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ s j, cost S (residue (P i) (f j - g i)) n < tol j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hm : Tiny S (residue (P i) (f j - g i)) := by
      rw [← mem_hat,map_sub,hf,hg]
      exact hz j i hi
    exact Tendsto.eventually hm (gt_mem_nhds (tol_pos j))
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let a : Bundle S I := fun n => f (k n) n
  let y := vector S I a
  have each (j) (i) (hi : i ∈ s j) : y - x i ∈ hat (P i) := by
    rw [← hg i,show y = vector S I a from rfl,← map_sub,mem_hat]
    apply tendsto_order.mpr
    refine ⟨fun u hu => Eventually.of_forall fun _ => hu.trans_le (size_nonneg _ _),?_⟩
    intro ε hε
    filter_upwards [hk.eventually (eventually_ge_atTop j),hgood,
      (tol_zero.comp hk).eventually (gt_mem_nhds hε)] with n hn hg' htol
    exact lt_trans (hg' i (hs hn hi)) htol
  refine ⟨y,fun i => approx_mem _ _ ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw⟩ := h (insert i (s j))
  have hor := hb (insert i (s j))
  rw [Finset.inf_insert,inf_comm] at hor
  refine ⟨(s j).inf P, sub_lt_iff_lt_add'.mpr ((ht j).trans_le
    (add_le_add hor (le_of_lt hj))), y - w, ?_, ?_⟩
  · rw [hat_finite]
    intro l hl
    have hd := hat_sub (P l) (each j l hl) (hw l (Finset.mem_insert_of_mem hl))
    rwa [sub_sub_sub_cancel_right] at hd
  rw [sub_sub_sub_cancel_left]
  exact hw i (Finset.mem_insert_self ..)

#print axioms approx_mem
#print axioms diagonal
#print axioms all_meets
#print axioms compact_cosets

end Graviterra.Hat

end
end HatCompact

section HatGeometry

/-!
# Graviterra — arithmetic realization of the ranked geometric hypotheses

This module supplies the concrete geometric space for the lifting theorem.
The interface allows arbitrary cardinality of the test language. Its
continuity and compactness fields follow from the function-quotient model.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Cardinal ScalarWitness ScalarFibres
open scoped Cardinal

variable {S : System} {I J : Type}

lemma un_all (P : J → Label S Unit) :
    ∃ L : Label S Unit, un L = {v | ∀ i, v ∈ un (P i)} ∧
      ∀ b : ℝ, (∀ s : Finset J, b ≤ dim (s.inf P)) → b ≤ dim L := by
  obtain ⟨L,hL,hb⟩ := all_meets P
  exact ⟨L,by unfold un; rw [hL]; rfl,hb⟩

lemma un_finite (P : J → Label S Unit) (s : Finset J) :
    un (s.inf P) = {v | ∀ i ∈ s, v ∈ un (P i)} := by
  unfold un
  rw [hat_finite]
  rfl

lemma infs (A : Set (Set (Space S))) (ha : ∀ X ∈ A, Single X) : Single (⋂₀ A) := by
  choose P hp using fun i : A => ha i.val i.property
  obtain ⟨L,hL,_⟩ := un_all P
  refine ⟨L,hL.trans ?_⟩
  ext x
  simp only [hp, mem_sInter, mem_ofPred_eq, Subtype.forall]

def last (S : System) (I : Type) : Maps S Unit (Option I) :=
  fun _ => {
    toFun := fun x => plug 0 (x ())
    map_zero' := by ext i; cases i <;> rfl
    map_add' := by intros; ext i; cases i <;> simp [plug] }

lemma last_ok (S : System) (I : Type) :
    Compatible (last S I) (fun x => plug 0 (x ())) := by
  intro f
  ext i
  cases i with
  | none => rfl
  | some i => exact (map_zero (realize S)).symm

def test (S : System) (I : Type) (j : J) : Maps S (Option I ⊕ J) (Option I) :=
  fun _ => {
    toFun := fun z => plug (fun i => z (.inl (some i))) (z (.inl none) + z (.inr j))
    map_zero' := by ext i; cases i <;> simp [plug]
    map_add' := by intros; ext i; cases i <;> simp [plug,add_add_add_comm] }

lemma test_ok (S : System) (I : Type) (j : J) :
    Compatible (test S I j) (fun z => plug (fun i => z (.inl (some i)))
      (z (.inl none) + z (.inr j))) := by
  intro f
  ext i
  cases i with
  | none => exact (map_add (realize S) (fun n w => f n w (.inl none))
      (fun n w => f n w (.inr j))).symm
  | some i => rfl

lemma hat_fst (P : Label S (I ⊕ J)) : hat (fstLabel P) = left (hat P) :=
  hat_push _ (reindex_ok S Sum.inl) P

lemma hat_snd (P : Label S (I ⊕ J)) : hat (sndLabel P) = right (hat P) :=
  hat_push _ (reindex_ok S Sum.inr) P

lemma hat_ker [Fintype I] [Fintype J] (P : Label S (I ⊕ J)) :
    hat (kerLabel P) = kernel (hat P) :=
  hat_pull _ (extendZero_ok S I J) P

lemma vertical [Fintype I] {X : Set (Option I → Space S)} (h : Named X) : Single (vert X) := by
  obtain ⟨P,rfl⟩ := h
  refine ⟨pull (last S I) P,?_⟩
  unfold un
  rw [hat_pull _ (last_ok S I)]
  rfl

lemma named_probe [Fintype I] [Fintype J] {K : Set (Space S)}
    {X : J → Set (Option I → Space S)} (hk : Single K) (hx : ∀ j, Named (X j)) :
    Named (probe K X) := by
  obtain ⟨P,rfl⟩ := hk
  choose Q hq using hx
  let a (j : J) := fun _ : Unit => (Sum.inr j : Option I ⊕ J)
  let R := fun j => pull (reindex S (a j)) P ⊓ pull (test S I j) (Q j)
  obtain ⟨L,hL,_⟩ := all_meets R
  refine ⟨L,hL.trans ?_⟩
  ext z
  refine forall_congr' fun j => ?_
  unfold R
  rw [hat_inf,hat_pull _ (reindex_ok S (a j)),hat_pull _ (test_ok S I j),hq]
  rfl

lemma product_rank [Fintype J] (K : J → Set (Space S)) (h : ∀ j, Single (K j)) :
    rank (box K) = ∑ j, weight (K j) := by
  choose P hp using h
  have he : box K = hat (productLabel P) := by rw [hat_product]; simp only [hp,box]
  rw [he,rank_hat,product_dim]
  exact Finset.sum_congr rfl fun j _ => by rw [← hp, weight_un]

lemma rich {K : Set (Space S)} (h : Single K) :
    ∃ v : (𝔠 : Cardinal.{0}).ord.ToType → Space S, (∀ i, v i ∈ K) ∧
      ∀ {J : Type} [Fintype J] (f : J → (𝔠 : Cardinal.{0}).ord.ToType), Injective f →
        ∀ {P : Set (J → Space S)}, Named P → v ∘ f ∈ P → box (fun _ : J => K) ⊆ P := by
  obtain ⟨P,rfl⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType 𝔠).trans card_path.symm)
  refine ⟨fun i => realize S (rawRead P (e i)),fun i => read_mem _ _,?_⟩
  intro J _ f hf X hx
  obtain ⟨Q,rfl⟩ := hx
  exact read_rich P (e ∘ f) (e.injective.comp hf) Q

def geometry (S : System) : Geometry (Space S) 𝔠 where
  unary := Single
  label := Named
  r := weight
  d := rank
  strict := un_strict
  meet := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact ⟨_,un_inf P Q⟩
  infs := infs
  full := ⟨_,hat_top _ _⟩
  vertical := vertical
  probe_ok := named_probe
  projection := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    exact ⟨_,hat_snd P⟩
  product := product_rank
  nullity := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    rw [← hat_fst,← hat_ker,rank_hat,rank_hat,rank_hat]
    exact nullity P
  mass := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    rw [← hat_fst,rank_hat]
    exact dim_bound _
  contract := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    rw [← hat_snd,rank_hat,rank_hat]
    exact push_le _ _
  rich := rich

theorem infBound (S : System) : ScalarMeets.InfBound (geometry S) := by
  intro J X hx b hb
  choose P hp using fun j => (show Single (X j) from hx j)
  obtain ⟨L,hL,hb'⟩ := un_all P
  have he : {v | ∀ i, v ∈ X i} = un L := by rw [hL]; simp only [hp]
  change b ≤ weight _
  rw [he,weight_un]
  apply hb' b
  intro s
  have h : {v | ∀ i ∈ s, v ∈ X i} = un (s.inf P) := by rw [un_finite]; simp only [hp]
  rw [← weight_un,← h]
  exact hb s

lemma directed_fip {V A : Type} [Nonempty A] (F : A → Set V)
    (hd : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (s : Finset A) :
    ∃ j, ∀ i ∈ s, F j ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := hd i j
    refine ⟨k,?_⟩
    intro l hl x hx
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact (hk hx).1
    exact hj l hl (hk hx).2

theorem compact (S : System) :
    CosetCompact (fun L : {L : Set (Space S) // (geometry S).unary L} => L.val) := by
  intro A _ F hn hc hd
  choose x hx using hn
  choose L hl using hc
  choose P hp using fun i => (show Single (L i).val from (L i).property)
  have he (i : A) (v : Space S) :
      v ∈ F i ↔ (fun _ : Unit => v) - (fun _ => x i) ∈ hat (P i) := by
    have h : v ∈ F i ↔ v - x i ∈ (L i).val := hl i (x i) (hx i) v
    rw [← hp i] at h
    exact h
  have hf (s : Finset A) : ∃ y, ∀ i ∈ s, y - (fun _ : Unit => x i) ∈ hat (P i) := by
    obtain ⟨j,hj⟩ := directed_fip F hd s
    exact ⟨fun _ => x j,fun i hi => (he i _).mp (hj i hi (hx j))⟩
  obtain ⟨v,hv⟩ := compact_cosets P (fun i _ => x i) hf
  exact ⟨v (),fun i => (he i _).mpr (hv i)⟩

def ranked (S : System) : ScalarMeets.Space (Space S) 𝔠 where
  G := geometry S
  infBound := infBound S
  compact := compact S

#print axioms geometry
#print axioms infBound
#print axioms compact
#print axioms ranked

end Graviterra.Hat

end
end HatGeometry

section HatOperations

/-!
# Graviterra — the finite arithmetic behind the table operations

We show that substitutions, existential projections, addition, operator
graphs and rational scalar graphs are literal arithmetic hats. Sequences
of ordinary integers act on every hat, including every graph.
-/

noncomputable section
namespace Graviterra.Hat

open Function Set ScalarWitness
open scoped Topology

variable {S : System} {I J : Type}

def substMap (S : System) (a : I → Option J) : Maps S J I := fun _ =>
  { toFun := fun v => plug v 0 ∘ a
    map_zero' := by ext i; cases he : a i <;> simp [he,plug]
    map_add' := by intros; ext i; cases he : a i <;> simp [he,plug] }

lemma subst_ok (S : System) (a : I → Option J) :
    Compatible (substMap S a) (fun v => plug v 0 ∘ a) := by
  intro f
  ext i
  change plug (vector S J f) 0 (a i) = realize S (fun n w => plug (f n w) 0 (a i))
  cases a i with
  | none => exact (map_zero (realize S)).symm
  | some _ => rfl

lemma named_sub [Fintype I] [Fintype J] (a : I → Option J) {P : Set (I → Space S)}
    (h : Named P) : Named {v : J → Space S | plug v 0 ∘ a ∈ P} := by
  obtain ⟨Q,rfl⟩ := h
  exact ⟨_,hat_pull _ (subst_ok S a) Q⟩

lemma named_drop {P : Set (Option I → Space S)} (h : Named P) :
    Named {u | ∃ v, plug u v ∈ P} := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨_,(hat_push _ (reindex_ok S some) Q).trans ?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have he : plug (y ∘ some) (y none) = y := by ext i; cases i <;> rfl
    exact ⟨_,he.symm ▸ hy⟩
  rintro ⟨v,hv⟩
  exact ⟨plug x v,hv,rfl⟩

lemma named_cap [Fintype I] {P Q : Set (I → Space S)} (hp : Named P) (hq : Named Q) :
    Named (P ∩ Q) := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact ⟨_,hat_inf A B⟩

lemma flip_le [Fintype I] [Fintype J] {P : Set (I ⊕ J → Space S)} (hp : Named P) :
    Named {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ P} ∧
    rank {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ P} ≤ rank P := by
  obtain ⟨A,rfl⟩ := hp
  let B := push (reindex S (@Sum.swap J I)) A
  have he : hat B = {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ hat A} := by
    rw [show B = _ from rfl,hat_push _ (reindex_ok S Sum.swap)]
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      have h : v ∘ Sum.swap ∘ Sum.swap = v := by ext i; cases i <;> rfl
      change v ∘ Sum.swap ∘ Sum.swap ∈ hat A
      rwa [h]
    intro hu
    exact ⟨u ∘ Sum.swap,hu,by ext i; cases i <;> rfl⟩
  refine ⟨⟨B,he⟩,?_⟩
  rw [← he,rank_hat,rank_hat]
  exact push_le _ _

lemma flip_rank [Fintype I] [Fintype J] {P : Set (I ⊕ J → Space S)} (hp : Named P) :
    rank P = rank {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ P} := by
  obtain ⟨hQ,h₁⟩ := flip_le hp
  have h₂ := (flip_le hQ).2
  have he : {v : I ⊕ J → Space S | (v ∘ Sum.swap) ∘ Sum.swap ∈ P} = P := by
    ext v
    have e : (v ∘ Sum.swap) ∘ Sum.swap = v := by ext i; cases i <;> rfl
    simp only [mem_ofPred_eq,e]
  simp only [mem_ofPred_eq,he] at h₂
  exact le_antisymm h₂ h₁

def difference (S : System) (F G : Operators S) : Maps S Bool Unit := fun n =>
  { toFun := fun x _ => F n (x false) - G n (x true)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_sub_add_comm] }

lemma difference_ok (S : System) (F G : Operators S) :
    Compatible (difference S F G)
      (fun x _ => liftEnd S F (x false) - liftEnd S G (x true)) := by
  intro f
  ext
  exact (map_sub (realize S) (fun n w => F n (f n w false)) (fun n w => G n (f n w true))).symm

lemma named_equation (S : System) (F G : Operators S) :
    Named {u : Bool → Space S | liftEnd S F (u false) = liftEnd S G (u true)} := by
  refine ⟨_,(hat_pull _ (difference_ok S F G) ⊥).trans ?_⟩
  rw [hat_bot]
  ext u
  simp [funext_iff,sub_eq_zero]

lemma named_graph (S : System) (T : Operators S) :
    Named {u : Bool → Space S | liftEnd S T (u false) = u true} := by
  simpa only [map_one, AddMonoid.End.one_apply] using named_equation S T 1

lemma named_diag (S : System) : Named {u : Bool → Space S | u false = u true} := by
  simpa only [map_one, AddMonoid.End.one_apply] using named_graph S 1

def addTest (S : System) : Maps S (Option Bool) Unit := fun _ =>
  { toFun := fun u _ => u (some false) + u (some true) - u none
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp only [Pi.add_apply]; rw [add_add_add_comm, add_sub_add_comm] }

lemma addTest_ok (S : System) : Compatible (addTest S)
    (fun u _ => u (some false) + u (some true) - u none) := by
  intro f
  ext
  let g := fun i n w => f n w i
  change realize S (g (some false)) + realize S (g (some true)) - realize S (g none) =
    realize S (g (some false) + g (some true) - g none)
  rw [map_sub,map_add]

lemma named_add (S : System) :
    Named {u : Option Bool → Space S | u (some false) + u (some true) = u none} := by
  refine ⟨_,(hat_pull _ (addTest_ok S) ⊥).trans ?_⟩
  rw [hat_bot]
  ext u
  simp [funext_iff,sub_eq_zero]

/-- A scalar sequence, as a ring homomorphism into the table center. -/
def scalarSeq (S : System) : (ℕ → ℤ) →+* AddMonoid.End (Space S) :=
  (liftEnd S).comp (RingHom.pi (fun n =>
    (Int.castRingHom (AddMonoid.End (S.V n))).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) n)))

theorem scalarSeq_apply (S : System) (a : ℕ → ℤ) (f : Raw S) :
    scalarSeq S a (realize S f) = realize S (fun n w => a n • f n w) := rfl

lemma scalarSeq_const (S : System) (a : ℤ) (x : Space S) :
    scalarSeq S (fun _ => a) x = a • x := by
  obtain ⟨f,rfl⟩ := onto S x
  exact map_zsmul (realize S) a f

theorem scalarSeq_preserve (S : System) (a : ℕ → ℤ) {P : Set (I → Space S)}
    (h : Named P) (u : I → Space S) (hu : u ∈ P) : scalarSeq S a ∘ u ∈ P := by
  obtain ⟨Q,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := hu
  exact ⟨fun n w => a n • f n w,fun n w => (Q n).zsmul_mem (hf n w) (a n),rfl⟩

theorem scalarSeq_commute (S : System) (a : ℕ → ℤ) {T : Space S → Space S}
    (h : Named {u : Bool → Space S | T (u false) = u true}) (x : Space S) :
    scalarSeq S a (T x) = T (scalarSeq S a x) :=
  Eq.symm (show T (scalarSeq S a x) = scalarSeq S a (T x) from
    scalarSeq_preserve S a h (fun b => cond b (T x) x) rfl)

theorem scalarSeq_graph (S : System) (a : ℕ → ℤ) :
    Named {u : Bool → Space S | scalarSeq S a (u false) = u true} :=
  named_graph S (fun n => (a n : AddMonoid.End (S.V n)))

theorem named_rat (S : System) [Module ℚ (Space S)] (q : ℚ) :
    Named {u : Bool → Space S | q • u false = u true} := by
  have he : {u : Bool → Space S | q • u false = u true} =
      {u | scalarSeq S (fun _ => q.num) (u false) =
        scalarSeq S (fun _ => (q.den : ℤ)) (u true)} := by
    ext u
    rw [mem_ofPred_eq,mem_ofPred_eq,scalarSeq_const,scalarSeq_const,← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← (smul_right_injective _ hd).eq_iff,← mul_smul,Rat.den_mul_eq_num]
  rw [he]
  exact named_equation S (fun n => (q.num : AddMonoid.End (S.V n)))
    (fun n => ((q.den : ℤ) : AddMonoid.End (S.V n)))

#print axioms named_sub
#print axioms named_drop
#print axioms flip_rank
#print axioms named_graph
#print axioms named_add
#print axioms scalarSeq_preserve
#print axioms scalarSeq_commute
#print axioms named_rat

end Graviterra.Hat

end
end HatOperations

section HatTable

/-!
# Graviterra — the original arithmetic table as a complete ranked ambient model

Every named predicate is a literal hat. No disintegration, chosen coordinates
in a rank completion, or comparison with a different model is needed.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Cardinal ScalarWitness ScalarTerms
open scoped Cardinal

variable (S : System)

def table : Old (Space S) where
  has := Named
  full := ⟨_,hat_top S _⟩
  cap := named_cap
  sub := named_sub
  drop h := named_drop h
  diag := named_diag S

def ambient : Ambient (ranked S) where
  alg := table S
  label h := h
  zero := by
    rintro _ _ _ ⟨P,rfl⟩
    exact hat_zero _
  diff := by
    rintro _ _ _ ⟨P,rfl⟩
    exact fun hx hy => hat_sub P hx hy

theorem ranks : ScalarTable.Ranks (ambient S) where
  add := named_add S
  empty := by
    intro I _
    change rank ({0} : Set (I → Space S)) = _
    rw [← hat_bot,rank_hat,dim_bot]
  whole := by
    intro I _
    change rank (univ : Set (I → Space S)) = _
    rw [← hat_top,rank_hat,dim_top]
  strict := by
    rintro I _ _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩ h he
    change rank (hat P) < rank (hat Q)
    rw [rank_hat,rank_hat]
    exact dim_strict h he
  one := by
    rintro _ ⟨P,rfl⟩
    exact (rank_hat P).trans (weight_un P).symm
  flip := flip_rank

theorem linear [Module ℚ (Space S)] : WithLinear (table S) ℚ where
  scalar := named_rat S
  sum := named_add S

theorem rational_linear (h : CharZeroDefect S) :
    letI := rational S h
    WithLinear (table S) ℚ := by
  let _ := rational S h
  exact linear S

theorem has_graph (T : Operators S) : (ambient S).alg.has (graph (liftEnd S T)) :=
  named_graph S T

theorem has_scalar (a : ℕ → ℤ) : (ambient S).alg.has (graph (scalarSeq S a)) :=
  scalarSeq_graph S a

theorem central (a : ℕ → ℤ) {T : Space S → Space S}
    (h : (ambient S).alg.has (graph T)) (x : Space S) :
    scalarSeq S a (T x) = T (scalarSeq S a x) :=
  scalarSeq_commute S a h x

theorem preserve (a : ℕ → ℤ) {I : Type} {P : Set (I → Space S)}
    (h : (ambient S).alg.has P) (u : I → Space S) (hu : u ∈ P) :
    scalarSeq S a ∘ u ∈ P := scalarSeq_preserve S a h u hu

theorem space_sum : #(Space S ⊕ Space S) ≤ 𝔠 := by
  rw [mk_sum,card_space,lift_id,continuum_add_self]

#print axioms table
#print axioms ambient
#print axioms ranks
#print axioms linear
#print axioms rational_linear
#print axioms has_graph
#print axioms central
#print axioms preserve
#print axioms space_sum

end Graviterra.Hat

end
end HatTable

section ScalarOrdinary

/-!
# Graviterra — ordinary scalars are arithmetic, central, and preserve all labels

The integral action is represented by a sequence of integer multipliers.
A fraction acts by one equation between these multipliers. This proves
both the arithmetic graph condition and stability of all arithmetic labels.
-/

noncomputable section
namespace Graviterra.Dyadic

open Set Function Hat ScalarTable ScalarTerms
variable {S : Hat.System} (B : Alphabet S)

def representatives (x : Int2) : ℕ → ℤ := fun n => ((ev (B.depth n) x).val : ℤ)

lemma integral_eq (x : Int2) : integral B x = scalarSeq S (representatives B x) := by
  apply congrArg (liftEnd S)
  funext n
  apply AddMonoidHom.ext
  intro v
  change (ev (B.depth n) x).val • v = ((ev (B.depth n) x).val : ℤ) • v
  exact (natCast_zsmul v _).symm

theorem description (z : Field2) :
    ∃ a b : ℕ → ℤ, Bijective (scalarSeq S b) ∧
      ∀ x, scalarSeq S b (ordinary B z x) = scalarSeq S a x := by
  obtain ⟨a,b,hb,hz⟩ := ScalarFractions.ratio (D := Int2) z
  refine ⟨representatives B a, representatives B b,?_,?_⟩
  · rw [← integral_eq]
    exact bij_end (integral_unit B b hb)
  intro x
  rw [← integral_eq,← integral_eq,← ordinary_base,← ordinary_base]
  have eq := congrArg (ordinary B) ((mul_comm _ z).trans hz)
  rw [map_mul] at eq
  exact DFunLike.congr_fun eq x

theorem arithmetic (z : Field2) :
    (ambient S).alg.has (ScalarTerms.graph (ordinary B z)) := by
  obtain ⟨a,b,hb,he⟩ := description B z
  have eq : ScalarTerms.graph (ordinary B z) =
      {u : Bool → Space S | scalarSeq S a (u false) = scalarSeq S b (u true)} := by
    ext u
    change ordinary B z (u false) = u true ↔ _
    rw [← hb.1.eq_iff,he]
    rfl
  rw [eq]
  exact named_equation S (fun n => (a n : AddMonoid.End (S.V n)))
    (fun n => (b n : AddMonoid.End (S.V n)))

theorem ordinary_central (z : Field2) {T : Space S → Space S}
    (ht : (ambient S).alg.has (ScalarTerms.graph T)) (x : Space S) :
    ordinary B z (T x) = T (ordinary B z x) := by
  obtain ⟨a,b,hb,he⟩ := description B z
  apply hb.1
  rw [he,Hat.central S b ht,he,Hat.central S a ht]

theorem ordinary_preserves (z : Field2) : Preserves (table S) (ordinary B z) := by
  intro I _ P hp u hu
  obtain ⟨a,b,hb,he⟩ := description B z
  let L := AddEquiv.ofBijective (scalarSeq S b) hb
  have eq := stabilized (L := L) (ranks S) (has_scalar S b) hp (preserve S b hp)
  have ha := preserve S a hp u hu
  obtain ⟨v,hv,heq⟩ := eq.symm.subset ha
  have same : ordinary B z ∘ u = v := by
    funext i
    exact hb.1 ((he _).trans (congrFun heq i).symm)
  rwa [same]

theorem ordinary_family : Family (ambient S) (fun x => ordinary B x) where
  has := arithmetic B
  commute a b := ordinary_central B a (arithmetic B b)
  sep a b h x he := by
    have hj := (ordinary_bij B (a-b) (sub_ne_zero.mpr h)).1
    apply hj
    erw [(ordinary B (a-b)).map_zero,map_sub]
    exact sub_eq_zero.mpr he

#print axioms description
#print axioms arithmetic
#print axioms ordinary_central
#print axioms ordinary_preserves
#print axioms ordinary_family

end Graviterra.Dyadic
end

end ScalarOrdinary

section ScalarCubic

/-!
# Graviterra — cubic transport gives the required orbit and separation

The old comparisons are the natural numbers in the dyadic field. They
and the powers with exponents 3^i are evaluations of distinct integral
polynomials. We derive all hypotheses about the orbit from one cubic
identity, injectivity at nonzero polynomials, and preservation of the old
predicates by the two concrete operators.
-/

noncomputable section
namespace Graviterra.Cubic

open Function Polynomial Hat ScalarTable ScalarTerms Graviterra.Dyadic Cardinal
open scoped Cardinal

variable {S : Hat.System}
abbrev End (S : Hat.System) := AddMonoid.End (Space S)

def q (n : ℕ) : Field2 := algebraMap Int2 Field2 (n : Int2)

theorem q_inj : Injective q :=
  (IsFractionRing.injective Int2 Field2).comp Nat.cast_injective

theorem q_scalar (B : Alphabet S) (n : ℕ) : ordinary B (q n) = n := by
  rw [q,ordinary_base,map_natCast]

def orbit (X : End S) (i : ℕ) : End S := X ^ (3^i)

def symbol : ℕ ⊕ ℕ → ℤ[X]
  | .inl n => n
  | .inr i => X ^ (3^i)

theorem symbol_inj : Injective symbol := by
  have ne (n i : ℕ) : symbol (.inl n) ≠ symbol (.inr i) := by
    intro h
    have e := congrArg natDegree h
    simp only [symbol,natDegree_natCast,natDegree_X_pow] at e
    exact (pow_ne_zero i (by decide : (3 : ℕ) ≠ 0)) e.symm
  rintro (n|i) (m|j) h
  · exact congrArg Sum.inl (Nat.cast_injective (R := ℤ[X]) h)
  · exact (ne n j h).elim
  · exact (ne m i h.symm).elim
  have e := congrArg natDegree h
  simp only [symbol,natDegree_X_pow] at e
  exact congrArg Sum.inr ((pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective e)

variable (B : Alphabet S) (T L : Operators S)

theorem mixture (a : ℕ ⊕ ℕ) :
    mix (ordinary B) q (orbit (liftEnd S T)) a = aeval (liftEnd S T) (symbol a) := by
  cases a with
  | inl n =>
    change ordinary B (q n) = aeval _ (n : ℤ[X])
    rw [q_scalar,map_natCast]
  | inr i =>
    change (liftEnd S T) ^ (3^i) = aeval _ ((X : ℤ[X]) ^ (3^i))
    rw [map_pow,aeval_X]

theorem mixed_family (reg : Regular S T) :
    Family (ambient S) (mix (ordinary B) q (orbit (liftEnd S T))) where
  has a := by
    rw [mixture,liftEnd_aeval]
    exact has_graph S _
  commute a b x := by
    rw [mixture,mixture]
    have e := congrArg (aeval (liftEnd S T)) (mul_comm (symbol a) (symbol b))
    rw [map_mul,map_mul] at e
    exact DFunLike.congr_fun e x
  sep a b h x he := by
    have hinj := (regular_bijective S T reg (symbol a - symbol b)
      (sub_ne_zero.mpr (symbol_inj.ne h))).1
    rw [mixture,mixture] at he
    apply hinj
    erw [(aeval (liftEnd S T) (symbol a - symbol b)).map_zero,map_sub]
    exact sub_eq_zero.mpr he

theorem powers_graph (i : ℕ) :
    (ambient S).alg.has (ScalarTerms.graph ((liftEnd S T)^i : End S)) := by
  rw [← map_pow]
  exact has_graph S _

theorem preserve_powers {D : Old (Space S)} {X : End S}
    (h : Preserves D X) (i : ℕ) : Preserves D (X^i : End S) := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact fun {_} [_] {_} _ _ hu => hu
  | succ i ih =>
    rw [pow_succ']
    exact fun {_} [_] {_} hp u hu => h hp _ (ih hp u hu)

theorem cube_iter {A : Type} [Monoid A] (u l : A) (cube : l*u = u^3*l) (i : ℕ) :
    l^i * u = u^(3^i) * l^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : SemiconjBy l u (u^3) := cube
    have e : l * u^(3^i) = (u^3)^(3^i) * l := h.pow_right _
    rw [pow_succ' l,mul_assoc,ih,← mul_assoc,e,mul_assoc,← pow_mul,pow_succ' 3]

theorem setup {D : Old (Space S)} (old : InAmbient (ambient S) D)
    (reg : Regular S T) (bij : Bijective (liftEnd S L))
    (cube : liftEnd S L * liftEnd S T = (liftEnd S T)^3 * liftEnd S L)
    (keep : Preserves D (liftEnd S T)) (over : Preserves D (liftEnd S L)) :
    Setup (ambient S) D (ordinary B) q (orbit (liftEnd S T)) where
  ranks := ranks S
  old := old
  inj := q_inj
  ordinary := ordinary_family B
  joint := mixed_family B T reg
  commute c i := ordinary_central B c (powers_graph T (3^i))
  keepC c := fun {_} [_] {_} hp => ordinary_preserves B c (old hp)
  keepU i := preserve_powers keep (3^i)
  orbit := by
    intro i
    have bi : Bijective ((liftEnd S L)^i : End S) := bij_end ((unit_end _ bij).pow i)
    refine ⟨AddEquiv.ofBijective _ bi,powers_graph L i,preserve_powers over i,?_,?_⟩
    · have e : orbit (liftEnd S T) 0 = liftEnd S T := by simp [orbit]
      rw [e]
      exact fun x => DFunLike.congr_fun (cube_iter (liftEnd S T) (liftEnd S L) cube i) x
    intro c x
    exact (ordinary_central B c (powers_graph L i) x).symm

#print axioms symbol_inj
#print axioms mixed_family
#print axioms cube_iter
#print axioms setup

end Graviterra.Cubic
end

end ScalarCubic
