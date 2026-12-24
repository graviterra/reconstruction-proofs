module
public import TetraStereo.Gap
public import TetraStereo.Maximum

/-!
# Graviterra · How much does a bound on the number of competitors buy?
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A near-minimum panel with spare capacity already determines the data for
every finite number of competitors. Count the strict witnesses with at least
two positive coordinates separately for each profile, outside an essential
panel for the supporting inequalities. A profile lacking a full-support
strict witness forces a whole group of additional measurements.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Cyclic
open Finset Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
    {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)} {m n : ℕ}
set_option maxHeartbeats 1100000

private def wins (A : Finset (D → ℝ)) (E : Finset (D → ℕ)) (a : D → ℝ) :=
  E.filter (fun w => strictAt A a w ∧ ∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j)

private theorem many (spare : A.card < m) {a : D → ℝ}
    (hits : ∀ T : Finset D, T.card + A.card ≤ m+1 →
      ∃ w ∈ E, strictAt A a w ∧ ∀ j ∈ T, 0 < w j)
    (miss : ∀ w ∈ E, strictAt A a w → ∃ j, w j = 0) :
    1 + (m+1-A.card) ≤ (wins A E a).card := by
  let W := wins A E a
  choose zero hz using fun v : ↥W =>
    miss v.val (mem_filter.mp v.property).1 (mem_filter.mp v.property).2.1
  let S := W.attach.image zero
  have le : S.card ≤ W.card := card_image_le.trans (by simp)
  by_contra! h
  change W.card < _ at h
  have hd : 2 ≤ (univ : Finset D).card := by
    rw [card_univ]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  obtain ⟨T,sub,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S)
    (le_max_left S.card 2) (max_le (card_le_univ S) hd)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨w,hw,win,pos⟩ := hits T (by omega)
  have v : w ∈ W := mem_filter.mpr ⟨hw,win,i,j,ne,pos i hi,pos j hj⟩
  let u : ↥W := ⟨w,v⟩
  have hit := pos (zero u) (sub (mem_image_of_mem _ (mem_attach _ u)))
  exact hit.ne' (hz u)

/-- For each profile in U the panel contains no everywhere-positive strict win.
Each such profile costs at least m+1−|A| extra measurements above the optimum. -/
theorem defect_bound (spare : A.card < m) (data : covers H Set.univ A)
    (exposed : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (ok : Determines H m E)
    (best : IsLeast {t | ∃ Q : Finset (D → ℕ), Determines H m Q ∧ Q.card = t} n)
    (U : Finset (D → ℝ)) (inside : U ⊆ A)
    (miss : ∀ a ∈ U, ∀ w ∈ E, strictAt A a w → ∃ j, w j = 0) :
    n + (m+1-A.card) * U.card ≤ E.card := by
  obtain ⟨full,hits⟩ := (spare_iff A H E m spare data exposed).mp ok
  obtain ⟨B,sub,ess⟩ := reduce (show CompletePanel H E from full)
  obtain ⟨F,ub,det⟩ := Graviterra.Facets.upper spare data exposed ess.1
  have opt : n ≤ B.card + A.card := (best.2 (show F.card ∈ _ from ⟨F,det,rfl⟩)).trans ub
  have separate : (A : Set (D → ℝ)).PairwiseDisjoint (wins A E) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro w wa wb
    exact ((mem_filter.mp wa).2.1 _ hb ne.symm).not_ge ((mem_filter.mp wb).2.1 _ ha ne).le
  have outside : Disjoint B (A.biUnion (wins A E)) := by
    apply Finset.disjoint_left.mpr
    intro w hw mem
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp mem
    obtain ⟨_,win,i,j,ne,pi,pj⟩ := mem_filter.mp h
    exact ess.2 _ hw (remove_strict data ess.1 ha win ne pi pj)
  have total : B.card + (∑ a ∈ A, (wins A E a).card) ≤ E.card := by
    rw [← card_biUnion separate,← card_union_of_disjoint outside]
    apply card_le_card
    intro w hw
    rcases mem_union.mp hw with h|h
    · exact sub h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    exact (mem_filter.mp ha).1
  have charge : A.card + (m+1-A.card)*U.card ≤ ∑ a ∈ A, (wins A E a).card := by
    have counts : (∑ a ∈ A, (1 + if a ∈ U then m+1-A.card else 0)) =
        A.card + (m+1-A.card)*U.card := by
      rw [sum_add_distrib,← sum_filter,show A.filter (fun a => a ∈ U) = U by
        ext a
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨inside h,h⟩⟩]
      simp [Nat.mul_comm]
    rw [← counts]
    refine sum_le_sum ?_
    intro a ha
    split
    · next h => exact many spare (hits a ha) (miss a h)
    · obtain ⟨i,j,ne⟩ := exists_pair_ne D
      obtain ⟨w,hw,win,pos⟩ := hits a ha {i,j} (by rw [card_pair ne]; omega)
      exact card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,win,i,j,ne,pos i (by simp),pos j (by simp)⟩⟩
  omega

/-- The same panel is valid at every finite capacity if its excess is below the gap. -/
theorem capacity_gap (spare : A.card < m) (data : covers H Set.univ A)
    (exposed : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (ok : Determines H m E)
    (best : IsLeast {t | ∃ Q : Finset (D → ℕ), Determines H m Q ∧ Q.card = t} n)
    (near : E.card < n + (m+1-A.card)) : ∀ r, Determines H r E := by
  have all (a) (ha : a ∈ A) : ∃ w ∈ E, strictAt A a w ∧ ∀ j, 0 < w j := by
    by_contra! fail
    have bound := defect_bound spare data exposed ok best {a} (singleton_subset_iff.mpr ha)
      (by
        intro b hb w hw h
        rw [mem_singleton.mp hb] at h
        obtain ⟨j,hj⟩ := fail w hw h
        exact ⟨j, Nat.eq_zero_of_le_zero hj⟩)
    simp only [card_singleton,mul_one] at bound
    exact near.not_ge bound
  intro r B card matchB
  have room : A.card < max m r := spare.trans_le (le_max_left _ _)
  have det : Determines H (max m r) E := by
    apply (spare_iff A H E _ room data exposed).mpr
    refine ⟨((spare_iff A H E m spare data exposed).mp ok).1,?_⟩
    intro a ha T _
    obtain ⟨w,mem,win,pos⟩ := all a ha
    exact ⟨w,mem,win,fun j _ => pos j⟩
  exact det B (card.trans (le_max_right _ _)) matchB

/-- In dimension m+1 the first possible failure of universality occurs.
The one-profile optimum is m+2. A panel of excess m works up to m
competitors and fails as soon as one more competitor is allowed. -/
theorem gap_attained (hm : 2 ≤ m) (dim : Fintype.card D = m+1) :
    ∃ E : Finset (D → ℕ),
      IsLeast {t | ∃ Q : Finset (D → ℕ), Determines 0 m Q ∧ Q.card = t} (m+2) ∧
      E.card = (m+2)+m ∧ Determines 0 m E ∧ ¬ Determines 0 (m+1) E := by
  let P : Finset (D → ℝ) := {0}
  let H : (D → ℕ) → ℝ := 0
  have k : P.card = 1 := card_singleton _
  have room : P.card < m := by omega
  have data : covers H Set.univ P := by simp [P,H,covers,eval]
  have win (a) (ha : a ∈ P) (w) : strictAt P a w := by
    rw [show a = 0 from mem_singleton.mp ha]
    simp [P,strictAt]
  have exposed : ∀ a ∈ P, ∃ w, strictAt P a w ∧ ∀ j, 0 < w j :=
    fun a ha => ⟨1,win a ha _,fun _ => Nat.zero_lt_one⟩
  let X := (univ : Finset D).image coord
  have full : CompletePanel H X := by
    intro x hx v
    have nonpos (i : D) : x i ≤ 0 := by
      rw [← read_coord x i]
      exact hx _ (mem_image_of_mem _ (mem_univ _))
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (nonpos i)
  have size : X.card ≤ m+1 := card_image_le.trans (by simp [dim])
  have low (Q : Finset (D → ℕ)) (hQ : Determines H m Q) : m+2 ≤ Q.card := by
    have b := (spare_minimum (D:=D) (k:=1) (m:=m) (by decide) (by omega)).2
      (show Q.card ∈ _ from ⟨P,H,Q,k,data,exposed,hQ,rfl⟩)
    rw [threshold_one,dim] at b
    omega
  have opt : IsLeast {t | ∃ Q : Finset (D → ℕ), Determines H m Q ∧ Q.card = t} (m+2) := by
    obtain ⟨Q,b,hQ⟩ := Graviterra.Facets.upper room data exposed full
    have l := low Q hQ
    refine ⟨⟨Q,hQ,by omega⟩,?_⟩
    rintro t ⟨W,hW,rfl⟩
    exact low W hW
  let off (i j : D) := if j = i then (0 : ℕ) else 1
  let E := X ∪ univ.image off
  have det : Determines H m E := by
    apply (spare_iff P H E m room data exposed).mpr
    refine ⟨fun x hx => full x (fun w hw => hx w (mem_union_left _ hw)),?_⟩
    intro a ha T hT
    obtain ⟨i,hi⟩ : ∃ i, i ∉ T := by
      by_contra! h
      have le := card_le_card (show (univ : Finset D) ⊆ T from fun j _ => h j)
      rw [card_univ,dim] at le
      omega
    refine ⟨off i,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),win a ha _,?_⟩
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [off,ne]
  have miss (w) (hw : w ∈ E) : ∃ j, w j = 0 := by
    rcases mem_union.mp hw with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,ne⟩ := exists_ne i
      exact ⟨j,by simp [coord,ne]⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,by simp [off]⟩
  refine ⟨E,opt,?_,det,?_⟩
  · have lb := defect_bound room data exposed det opt P (by exact subset_rfl)
      (fun _ _ w hw _ => miss w hw)
    have ub : E.card ≤ X.card + (univ : Finset D).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    rw [k,mul_one] at lb
    rw [card_univ,dim] at ub
    omega
  intro h
  obtain ⟨w,hw,_,pos⟩ := ((spare_iff P H E (m+1) (by omega) data exposed).mp h).2
    0 (by simp [P]) univ (by simp [k,dim])
  obtain ⟨j,hj⟩ := miss w hw
  exact (pos j (mem_univ _)).ne' hj

/-- The same natural-valued generators and panel work at every finite capacity.
The panel is simultaneously optimal at all capacities strictly above k. -/
def UniformModel (D : Type) [Fintype D] (k n : ℕ) : Prop :=
  ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
    A.card = k ∧ covers H Set.univ A ∧
    (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
    (∀ a ∈ A, ∀ j, ∃ z : ℕ, a j = z) ∧
    E.card = n ∧ (∀ r, Determines H r E) ∧
    ∀ m, k < m → ∀ Q : Finset (D → ℕ), Determines H m Q → n ≤ Q.card

private theorem promote {k : ℕ} (size : A.card = k) (data : covers H Set.univ A)
    (exposed : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (integral : ∀ a ∈ A, ∀ j, ∃ z : ℕ, a j = z)
    (best : IsLeast {t | ∃ Q : Finset (D → ℕ), Determines H (k+1) Q ∧ Q.card = t} n) :
    UniformModel D k n := by
  obtain ⟨E,ok,e⟩ := best.1
  have stable := capacity_gap (A:=A) (by omega) data exposed ok best (by omega)
  refine ⟨A,H,E,size,data,exposed,integral,e,stable,?_⟩
  intro m room Q hQ
  have lower : Determines H (k+1) Q := fun B bound => hQ B (bound.trans room)
  exact best.2 (show Q.card ∈ _ from ⟨Q,lower,rfl⟩)

/-- Each cyclic extremum has a single integral realization that remains optimal
simultaneously at every spare capacity. -/
theorem uniform_extrema (D : Type) [Fintype D] [Nontrivial D] {k : ℕ} (pos : 0 < k) :
    IsLeast {n | UniformModel D k n} (k + threshold (Fintype.card D) k) ∧
    IsGreatest {n | UniformModel D k n} (k + F (Fintype.card D) (k + Fintype.card D) - 1) := by
  have bounds (t : ℕ) (u : UniformModel D k t) :
      k + threshold (Fintype.card D) k ≤ t ∧
      t ≤ k + F (Fintype.card D) (k + Fintype.card D) - 1 := by
    obtain ⟨P,G,E,size,data,exposed,_,e,ok,low⟩ := u
    have best : IsLeast {s | ∃ Q : Finset (D → ℕ), Determines G (k+1) Q ∧ Q.card = s} t := by
      refine ⟨⟨E,ok _,e⟩,?_⟩
      rintro s ⟨Q,hQ,rfl⟩
      exact low _ (Nat.lt_succ_self k) _ hQ
    have b := panel_interval (A:=P) (by omega) data exposed best
    rw [size] at b
    omega
  obtain ⟨P,G,size,data,exposed,integral,_,best⟩ :=
    integer_minimum (D:=D) pos (Nat.lt_succ_self k)
  obtain ⟨Q,J,sq,dq,eq,iq,bq⟩ := integral_max D pos (Nat.lt_succ_self k)
  exact ⟨⟨promote size data exposed integral best, fun u hu => (bounds u hu).1⟩,
    ⟨promote sq dq eq (fun a ha j => (iq a ha j).2) bq, fun u hu => (bounds u hu).2⟩⟩

/-- A binomial test for the existence of one universally valid, simultaneously
optimal panel of at most b measurements with k integral generators. -/
theorem budget_frontier (D : Type) [Fintype D] [Nontrivial D] {k b : ℕ} (pos : 0 < k) :
    (∃ n ≤ b, UniformModel D k n) ↔
      k + Fintype.card D ≤ b ∧ k+1 ≤ F (Fintype.card D) (b-k) := by
  have least := (uniform_extrema D pos).1
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  constructor
  · rintro ⟨n,nb,u⟩
    have h := (least.2 (show n ∈ _ from u)).trans nb
    obtain ⟨d,p⟩ := (inverse (k:=k) (p:=b-k) hd).mp (by omega)
    exact ⟨by omega,p⟩
  rintro ⟨d,p⟩
  have t := (inverse (k:=k) (p:=b-k) hd).mpr ⟨by omega,p⟩
  exact ⟨k + threshold (Fintype.card D) k,by omega,least.1⟩

end Graviterra.Cyclic

#print axioms Graviterra.Cyclic.defect_bound
#print axioms Graviterra.Cyclic.capacity_gap
#print axioms Graviterra.Cyclic.gap_attained
#print axioms Graviterra.Cyclic.uniform_extrema
#print axioms Graviterra.Cyclic.budget_frontier
