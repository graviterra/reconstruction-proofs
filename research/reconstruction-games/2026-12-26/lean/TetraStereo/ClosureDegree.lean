module
public import TetraStereo.ClosureAlgebraic
public import TetraStereo.GameAlternative
public import TetraStereo.GameNecessity
public import TetraStereo.GameLimit

@[expose] public section
/-!
# Graviterra • Direct degree obstruction at every positive finite threshold

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A dual obstruction at the threshold singles out its active columns.
A second separation produces the complementary neutral vector. The
result does not require a vertex, a regular pencil or a peeling hypothesis.
-/

noncomputable section
namespace Graviterra.Capped
open Graviterra.Absorption Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {r : ℝ}

theorem zero_profile {K : Type} [Fintype K] {f : K → ℝ}
    (nn : ∀ i, 0 ≤ f i) (sum : (∑ i, f i) ≤ 0) (k : K) : f k = 0 :=
  le_antisymm ((single_le_sum (fun i _ => nn i) (mem_univ k)).trans sum) (nn k)

def loss (N : J → Set I) (i : I) (j : J) : ℝ := if i ∈ N j then 1 else 0
def gain (P : J → Set I) (i : I) (j : J) : ℝ := if i ∈ P j then 1 else 0

omit [Fintype I] [Fintype J] in
theorem gap (dis : ∀ j, Disjoint (P j) (N j)) (t : ℝ) (i : I) (j : J) :
    rowGap P N t i j = gain P i j - t * loss N i j := by
  by_cases h : i ∈ P j
  · simp [gain,loss,rowGap,h,Set.disjoint_left.mp (dis j) h]
  · simp only [gain,loss,rowGap,ite_eq_right h]
    split <;> ring

def costLoss (x : Mix I) (N : J → Set I) (j : J) := ∑ i, x.p i * loss N i j
def test (x : Mix I) (P N : J → Set I) (r : ℝ) (i : I) (j : J) :=
  if 0 < costLoss x N j then -(x.p i * rowGap P N r i j) else 1

variable {x : Mix I} (dis : ∀ j, Disjoint (P j) (N j))
variable (dual : ∀ j, (∑ i, x.p i * rowGap P N r i j) ≤ 0)

include dis dual in
omit [Fintype J] in
theorem inactive (j : J) (off : ¬ 0 < costLoss x N j) (i : I) (t : ℝ) :
    x.p i * rowGap P N t i j = 0 := by
  have neutral (a : I) : x.p a * loss N a j = 0 :=
    zero_profile (fun a => mul_nonneg (x.nonneg _) (by unfold loss;split <;> norm_num))
      (le_of_not_gt off) a
  have eq (a : I) (s : ℝ) : x.p a * rowGap P N s a j = x.p a * gain P a j := by
    rw [gap dis,mul_sub,mul_left_comm,neutral,mul_zero,sub_zero]
  rw [eq]
  have le := dual j
  simp_rw [eq] at le
  exact zero_profile (fun a => mul_nonneg (x.nonneg _) (by unfold gain;split <;> norm_num)) le i

variable (below : ∀ t, 0 ≤ t → t < r → Positive P N t)

include dis dual below in
theorem alternative_block (pos : 0 < r) (z : Mix I)
    (strict : ∀ j, 0 < ∑ i, z.p i * test x P N r i j) : False := by
  have nz : ∃ i, 0 < z.p i * x.p i := by
    by_contra! zero
    obtain ⟨a,pa⟩ := Game.pos_mass x
    obtain ⟨y,_,yes⟩ := below 0 le_rfl pos
    apply (yes a).not_ge
    apply le_of_mul_le_mul_left _ pa
    rw [mul_zero,mul_sum]
    apply sum_nonpos
    intro j _
    by_cases off : ¬ 0 < costLoss x N j
    · rw [mul_left_comm,inactive dis dual _ off,mul_zero]
    apply False.elim
    have vanish (i : I) : z.p i * x.p i = 0 :=
      le_antisymm (zero i) (mul_nonneg (z.nonneg _) (x.nonneg _))
    have act := not_not.mp off
    simpa [test,act,← mul_assoc,vanish] using strict j
  have near (j : J) : ∀ᶠ t in 𝓝[<] r,
      (∑ i, z.p i * (x.p i * rowGap P N t i j)) ≤ 0 := by
    by_cases act : 0 < costLoss x N j
    · let f (t : ℝ) := ∑ i, z.p i * (x.p i * rowGap P N t i j)
      have neg : f r < 0 := by simpa [f,test,act] using strict j
      have cont : Continuous f := by
        unfold f
        simp_rw [gap dis]
        fun_prop
      exact ((cont.continuousAt.eventually (gt_mem_nhds neg)).filter_mono
        nhdsWithin_le_nhds).mono fun _ h => le_of_lt h
    · exact Eventually.of_forall (fun t => by simp [inactive dis dual _ act])
  have h1 : ∀ᶠ t in 𝓝[<] r, 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pos)
  have h2 : ∀ᶠ t in 𝓝[<] r, t < r := self_mem_nhdsWithin
  obtain ⟨t,ht,lt,nonpos⟩ := (h1.and (h2.and (eventually_all.mpr near))).exists
  obtain ⟨y,ny,win⟩ := below t ht.le lt
  obtain ⟨a,ha⟩ := nz
  have gt : 0 < ∑ i, (z.p i * x.p i) * (∑ j, y j * rowGap P N t i j) :=
    sum_pos' (fun i _ => mul_nonneg (mul_nonneg (z.nonneg _) (x.nonneg _)) (win i).le)
      ⟨a,mem_univ _,mul_pos ha (win a)⟩
  simp only [mul_sum] at gt
  rw [sum_comm] at gt
  apply gt.not_ge
  exact sum_nonpos fun j _ => by
    simpa only [mul_sum,mul_assoc,mul_left_comm,mul_comm] using
      mul_nonpos_of_nonneg_of_nonpos (ny j) (nonpos j)


def masked (x : Mix I) (y : Mix J) (P : J → Set I) (i : I) (j : J) : ℚ :=
  if 0 < x.p i ∧ 0 < y.p j ∧ i ∈ P j then 1 else 0

theorem mask_right (y : Mix J) (R : J → Set I) {i : I} (hi : 0 < x.p i) :
    linQ (masked x y R) y.p i = ∑ j, y.p j * gain R i j := by
  apply sum_congr rfl
  intro j _
  rcases (y.nonneg j).eq_or_lt with eq|pos
  · simp [← eq]
  · simp [masked,gain,hi,pos];split <;> simp

theorem mask_left (y : Mix J) (R : J → Set I) {j : J} (hj : 0 < y.p j) :
    linQ (fun j i => masked x y R i j) x.p j = ∑ i, x.p i * gain R i j := by
  apply sum_congr rfl
  intro i _
  rcases (x.nonneg i).eq_or_lt with eq|pos
  · simp [← eq]
  · simp [masked,gain,hj,pos];split <;> simp

variable [Nonempty I] [Nonempty J]

include dual in
omit [Nonempty J] in
theorem neutral (y : Mix J) (bound : ∀ i, (∑ j, y.p j * test x P N r i j) ≤ 0) :
    (∀ j, 0 < y.p j → 0 < costLoss x N j ∧ (∑ i, x.p i * rowGap P N r i j) = 0) ∧
    (∀ i, 0 < x.p i → (∑ j, y.p j * rowGap P N r i j) = 0) := by
  let v (j : J) := ∑ i, test x P N r i j
  have hn (j) : 0 ≤ v j := by
    by_cases act : 0 < costLoss x N j
    · simpa [v,test,act] using dual j
    · simp [v,test,act]
  have total : (∑ j, y.p j * v j) = ∑ i, ∑ j, y.p j * test x P N r i j := by
    simp only [v,mul_sum]
    rw [sum_comm]
  have le : ∑ j, y.p j * v j ≤ 0 := total.le.trans (sum_nonpos fun i _ => bound i)
  have nn (j) := mul_nonneg (y.nonneg j) (hn j)
  have col (j) (hj : 0 < y.p j) :
      0 < costLoss x N j ∧ (∑ i, x.p i * rowGap P N r i j) = 0 := by
    have eq : v j = 0 := (mul_eq_zero.mp (zero_profile nn le j)).resolve_left hj.ne'
    by_cases act : 0 < costLoss x N j
    · exact ⟨act,by simpa [test,v,act] using eq⟩
    · simp [test,v,act] at eq
  refine ⟨col,?_⟩
  intro i hi
  have all : (∑ a, -(∑ j, y.p j * test x P N r a j)) ≤ 0 := by
    rw [sum_neg_distrib,← total]
    exact neg_nonpos.mpr (sum_nonneg fun j _ => nn j)
  have row := neg_eq_zero.mp (zero_profile (fun a => neg_nonneg.mpr (bound a)) all i)
  have eq : -(x.p i * ∑ j, y.p j * rowGap P N r i j) = 0 := by
    rw [mul_sum,← sum_neg_distrib,← row]
    refine sum_congr rfl fun j _ => ?_
    rcases (y.nonneg j).eq_or_lt with zero|pos
    · simp [← zero]
    · simp only [test,ite_eq_left (col j pos).1];ring
  exact (mul_eq_zero.mp (neg_eq_zero.mp eq)).resolve_left hi.ne'


include dis below in
theorem critical_degree (pos : 0 < r) (no : ¬ Positive P N r) :
    IsAlgebraic ℚ r ∧ (minpoly ℚ r).natDegree ≤ Fintype.card I ∧
      (minpoly ℚ r).natDegree ≤ Fintype.card J := by
  obtain ⟨x,left⟩ : ∃ x : Mix I, ∀ j, (∑ i, x.p i * rowGap P N r i j) ≤ 0 := by
    rcases Game.alternative (fun j i => rowGap P N r i j) with ⟨y,win⟩|good
    · exact False.elim (no ⟨_,y.nonneg,win⟩)
    · exact good
  obtain ⟨y,right⟩ : ∃ y : Mix J, ∀ i, (∑ j, y.p j * test x P N r i j) ≤ 0 := by
    rcases Game.alternative (test x P N r) with ⟨z,bad⟩|good
    · exact False.elim (alternative_block dis left below pos z bad)
    · exact good
  obtain ⟨col,row⟩ := neutral left y right
  let A := masked x y P
  let Q := masked x y N
  have hr (i : I) : linQ A y.p i = r * linQ Q y.p i := by
    rcases (x.nonneg i).eq_or_lt with eq|hi
    · simp [A,Q,linQ,masked,← eq]
    · rw [show A = masked x y P from rfl,show Q = masked x y N from rfl,
        mask_right y P hi,mask_right y N hi]
      apply sub_eq_zero.mp
      rw [mul_sum,← sum_sub_distrib,← row i hi]
      exact sum_congr rfl fun j _ => by rw [gap dis];unfold gain loss;ring
  have hl (j : J) :
      linQ (fun j i => A i j) x.p j = r * linQ (fun j i => Q i j) x.p j := by
    rcases (y.nonneg j).eq_or_lt with eq|hj
    · simp [A,Q,linQ,masked,← eq]
    · unfold A Q
      rw [mask_left y P hj,mask_left y N hj]
      apply sub_eq_zero.mp
      rw [mul_sum,← sum_sub_distrib,← (col j hj).2]
      exact sum_congr rfl fun i _ => by rw [gap dis];unfold gain loss;ring
  have hne : (∑ i, x.p i * linQ Q y.p i) ≠ 0 := by
    rw [swap_linQ]
    apply ne_of_gt
    obtain ⟨k,hk⟩ := Game.pos_mass y
    have strict (j : J) (hj : 0 < y.p j) :
        0 < y.p j * linQ (fun j i => Q i j) x.p j := by
      unfold Q
      rw [mask_left y N hj]
      exact mul_pos hj (col j hj).1
    refine sum_pos' (fun j _ => ?_) ⟨k,mem_univ _,strict _ hk⟩
    rcases (y.nonneg j).eq_or_lt with eq|hj
    · rw [← eq,zero_mul]
    · exact (strict j hj).le
  have hd := pencil_degree r A Q x.p y.p hr hl hne
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (linQ Q y.p))
  let := Module.Finite.span_of_finite ℚ (Set.finite_range y.p)
  have hu := hd (Submodule.span ℚ (Set.range (linQ Q y.p)))
    (fun i => Submodule.subset_span (Set.mem_range_self i))
  have hv := hd (Submodule.span ℚ (Set.range y.p)) (fun i => by
    unfold linQ
    refine Submodule.sum_mem _ fun j _ => ?_
    simpa [Algebra.smul_def] using
      (Submodule.span ℚ (Set.range y.p)).smul_mem (Q i j)
        (Submodule.subset_span (Set.mem_range_self j)))
  exact ⟨hu.1,hu.2.trans (span_count _),hv.2.trans (span_count _)⟩


section Closure
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}

def Released (C : Set V → Set V) (i : V) (A : Set V) (t : ℝ) :=
  ∃ k, ∀ (D : Type) [Fintype D] [Nonempty D] (s : V → D → ℝ),
    Admits C i A t s → Feasible A (benefit s i) (fun _ => 1) k

def wins (C : Set V → Set V) (i : V) (A : Set V) (z : Poles C i) : Set A :=
  {a | a.val ∈ z.val}

def losses (C : Set V → Set V) (i : V) (A : Set V) (z : Poles C i) : Set A :=
  {a | a.val ∉ C (insert i z.val)}

theorem as_matrix (cl : Closed C) (ne : A.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    Released C i A t ↔ Positive (wins C i A) (losses C i A) t := by
  let _ : Nonempty A := Set.nonempty_coe_sort.mpr ne
  rw [← integral_positive ht]
  unfold Released
  apply exists_congr
  intro k
  rw [← robust_iff cl ht]
  have eq (a : A) (z : Poles C i) :
      rowGap (wins C i A) (losses C i A) t a z = pencil C i t a.val z := by
    simp only [rowGap,wins,losses,Set.mem_ofPred,pencil,coeff]
    split_ifs <;> simp_all
  constructor
  · rintro ⟨x,cost,ok⟩
    refine ⟨x,cost,fun a _ => ?_⟩
    simp_rw [eq]
    exact ok a.val a.property
  · rintro ⟨x,cost,ok⟩
    refine ⟨x,cost,fun a ha => ?_⟩
    have win := ok ⟨a,ha⟩ trivial
    simp_rw [eq] at win
    exact win

theorem release_degree (cl : Closed C) (pos : 0 < r)
    (under : ∀ t, 0 ≤ t → t < r → Released C i A t) (no : ¬ Released C i A r) :
    IsAlgebraic ℚ r ∧ (minpoly ℚ r).natDegree ≤ Fintype.card A ∧
      (minpoly ℚ r).natDegree ≤ Fintype.card (Poles C i) := by
  have ne : A.Nonempty := by
    by_contra h
    apply no
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨0,fun _ _ _ _ _ => ⟨0,by simp,by simp⟩⟩
  let _ : Nonempty A := Set.nonempty_coe_sort.mpr ne
  obtain ⟨z,_⟩ := extend (i := i) (C := C) ⟨∅,cl.empty⟩ (Set.notMem_empty _)
  let _ : Nonempty (Poles C i) := ⟨z⟩
  have separate (e : Poles C i) : Disjoint (wins C i A e) (losses C i A e) :=
    Set.disjoint_left.mpr (fun _ h h' => h' (cl.ext _ (Or.inr h)))
  exact critical_degree separate
    (fun t ht lt => (as_matrix cl ne ht).mp (under _ ht lt)) pos
    (mt (as_matrix cl ne pos.le).mpr no)

end Closure

end Graviterra.Capped
